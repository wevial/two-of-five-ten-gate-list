"""drup_fast.py: a forward DRUP checker with two watched literals (research session 2026-09-26).

Same contract as optimal_circuit.drup_check (deletions ignored, which is sound: every kept
clause is implied by the formula): every added lemma must follow by unit propagation from
the original clauses plus earlier lemmas, and the empty clause must be derived.
The difference is speed: unit propagation uses watched literals and a persistent top-level
trail, instead of rescanning every clause to a fixpoint for each lemma.
"""


def drup_check_fast(cnf, proof, deletions=False):
    """deletions=True honours 'd' lines for clauses stored in the watch lists, but never
    retracts a literal already on the top-level trail (as drat-trim ignores unit deletions).
    Still sound: a retained literal was implied by clauses that were each implied by the
    formula, so it is itself implied by the formula; deleting clauses only removes
    propagation power, so it can reject but never accept more. It avoids the false
    rejection that recomputing the trail from live clauses caused, and keeps the watch
    lists short on long proofs."""
    watches = {}                     # literal -> list of clause ids watching it
    clauses = []
    deleted = []
    bykey = {}
    val = {}                         # literal -> True for assigned-true literals (both signs stored)
    trail = []

    def assign(l):
        val[l] = True
        val[-l] = False
        trail.append(l)

    def propagate(qhead):
        """Propagate trail[qhead:]; return False on conflict."""
        while qhead < len(trail):
            fl = -trail[qhead]               # this literal just became false
            qhead += 1
            ws = watches.get(fl)
            if not ws:
                continue
            i = 0
            while i < len(ws):
                ci = ws[i]
                if deleted[ci]:
                    ws[i] = ws[-1]
                    ws.pop()
                    continue
                c = clauses[ci]
                if c[0] == fl:               # keep the false watch at c[1]
                    c[0], c[1] = c[1], c[0]
                other = c[0]
                if val.get(other) is True:
                    i += 1
                    continue
                found = False
                for k in range(2, len(c)):
                    if val.get(c[k]) is not False:
                        c[1], c[k] = c[k], c[1]
                        watches.setdefault(c[1], []).append(ci)
                        ws[i] = ws[-1]
                        ws.pop()
                        found = True
                        break
                if found:
                    continue
                if val.get(other) is False:
                    return False, qhead
                assign(other)
                i += 1
        return True, qhead

    conflict_top = [False]
    qtop = [0]

    def add_clause(lits):
        lits = list(dict.fromkeys(lits))
        if any(-l in lits for l in lits):
            return                           # tautology
        if conflict_top[0]:
            return
        if not lits:
            conflict_top[0] = True
            return
        # order: non-false literals first
        lits.sort(key=lambda l: 0 if val.get(l) is not False else 1)
        if len(lits) == 1 or val.get(lits[1]) is False:
            l0 = lits[0]
            if val.get(l0) is False:
                conflict_top[0] = True
                return
            if val.get(l0) is None:
                assign(l0)
                ok, qtop[0] = propagate(qtop[0])
                if not ok:
                    conflict_top[0] = True
                    return
            if len(lits) == 1:
                return
        ci = len(clauses)
        clauses.append(lits)
        deleted.append(False)
        bykey.setdefault(tuple(sorted(lits)), []).append(ci)
        watches.setdefault(lits[0], []).append(ci)
        watches.setdefault(lits[1], []).append(ci)

    for c in cnf:
        add_clause(c)
    for line in proof:
        toks = line.split()
        if not toks:
            continue
        if toks[0] == 'd':
            if deletions:
                key = tuple(sorted(set(int(x) for x in toks[1:-1])))
                ids = bykey.get(key)
                if ids:
                    deleted[ids.pop()] = True
            continue
        lemma = [int(x) for x in toks[:-1]]
        if conflict_top[0]:
            return True                      # empty clause already implied at top level
        # RUP check: assume the negation of the lemma, propagate, expect conflict
        base = len(trail)
        ok = True
        conflict = False
        for l in lemma:
            v = val.get(-l)
            if v is False:                   # lemma literal already true at top level: implied
                conflict = True
                break
            if v is None:
                assign(-l)
        if not conflict:
            ok, _ = propagate(base)
            conflict = not ok
        for l in trail[base:]:
            del val[l]
            del val[-l]
        del trail[base:]
        if not conflict:
            return False
        if not lemma:
            return True
        add_clause(lemma)
    return conflict_top[0]
