"""lift6_audit.py (2026-12-18): audit a `lift6.py certify` ledger without running a solver (tree_audit.py's idea, for lists).

Usage:  cd research/circuits/sym6 && SEM=1 python3 -B lift6_audit.py <g> <r> <D,E,S|none> <list.jsonl> <depth> <cert.jsonl>
        CONTROL=1: negate the last unit of every cube before hashing; every line must then MISMATCH.

The claim a finished certificate makes: every model of  base(g, r) + cuts  is one of the models in <list.jsonl>, i.e.
    base + cuts + one blocking clause per listed model   is UNSAT.
`certify` proves it cube by cube and resumes by cube path alone. Here every UNSAT line is tied to a formula this checkout builds:
    base + cuts + the blocking clauses of the first `nmod` distinct models of <list.jsonl>, in file order + the cube's units,
whose sha256 prefix must equal the line's `sha` (table.run hashes the exact DIMACS text it hands to CaDiCaL and lratcheck).
A line with fewer blocking clauses than the list now has still counts: a formula that is UNSAT stays UNSAT with more clauses,
and the first `nmod` models are a subset of the list. Closure is then recomputed with this file's own code from the matching
UNSAT lines only:
    closed(cube) = a matching UNSAT line for it, or every child closed, a child being the cube plus one selector of the next
                   gate; that is a cover because the base has that gate's at-least-one clause (looked up here, per split).
SPLIT and TIMEOUT lines only say where to descend. "AUDIT CLOSED" says that for every leaf some run reported `VERIFIED UNSAT`
from lratcheck on exactly the formula named above, and that the leaves cover everything. It does not rerun lratcheck: that a
line was written by an honest run of table.run is trusted, as everywhere in this folder. A SAT line (a model the list lacked
when it was written) is reported and does not block closure: closure needs a matching UNSAT at or under every cube.
"""
import hashlib, itertools, json, os, sys, time
sys.path.insert(0, '/cache/pydeps')
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import lift6 as L
CS, S = L.CS, L.S

if __name__ == '__main__':
    vs, r, cutarg, lst, s0, led = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4], int(sys.argv[5]), sys.argv[6]
    v = tuple(map(int, vs)); cuts = set() if cutarg == 'none' else set(cutarg.split(','))
    control = os.environ.get('CONTROL') == '1'
    t0 = time.time()
    n, cnf, _, (sel, fbit, outsel, neg) = CS.setup(v, r, cuts, 1)
    bn, bcnf, bf, bsel, _, _ = S.base(v, r)
    assert bn == n and bsel == sel, 'the base and the cut formula number their selectors differently'
    tables = S.cubes(n, bcnf, bf, bsel, 1)[0]
    have = {tuple(sorted(c)) for c in cnf if len(c) > 3}
    blocks = L.blocks_of(n, sel, fbit, neg, lst)
    nv = max(abs(l) for c in cnf + blocks for l in c)
    text = lambda cl: ''.join(' '.join(map(str, c)) + ' 0\n' for c in cl).encode()
    body = text(cnf); btext = [text([b]) for b in blocks]
    pair = lambda g, j: list(itertools.combinations(range(g), 2))[j]
    def units_of(path):
        return list(tables[path[0]]) + [sel[(n + d,) + pair(n + d, j)] for d, j in enumerate(path[1:], 1)]
    def kids(path):
        g = n + len(path); ps = list(itertools.combinations(range(g), 2))
        assert tuple(sorted(sel[g, a, b] for a, b in ps)) in have, f'gate {g} has no at-least-one clause: its pairs are not a cover'
        return [path + (j,) for j in range(len(ps))]
    states = {}
    def sha_of(nm, units):
        assert all(abs(l) <= nv for l in units) and 0 <= nm <= len(blocks)
        key = (nm, len(units))
        if key not in states:
            h = hashlib.sha256(); h.update(f'p cnf {max(abs(l) for c in cnf + blocks[:nm] for l in c)} {len(cnf) + nm + len(units)}\n'.encode())
            h.update(body); h.update(b''.join(btext[:nm])); states[key] = h
        h = states[key].copy(); h.update(''.join(f'{l} 0\n' for l in units).encode())
        return h.hexdigest()[:16]
    rows = [json.loads(l) for l in open(led)]
    unsat, descend, bad, sat = set(), set(), [], []; ok = {'UNSAT': 0, 'TIMEOUT': 0, 'SAT': 0}; by_nm = {}; cpu = 0.0
    for e in rows:
        p = tuple(e['cube'])
        if e['status'] == 'SPLIT': descend.add(p); continue
        if e['status'] not in ok: bad.append((e['status'][:40], p)); continue
        u = units_of(p)
        if control: u = u[:-1] + [-u[-1]]
        nm = e.get('nmod', len(blocks))
        if nm > len(blocks) or sha_of(nm, u) != e['sha']: bad.append(('sha MISMATCH', e['status'], p)); continue
        ok[e['status']] += 1; cpu += e.get('cpu', 0)
        if e['status'] == 'UNSAT': unsat.add(p); by_nm[nm] = by_nm.get(nm, 0) + 1
        elif e['status'] == 'TIMEOUT': descend.add(p)
        else: sat.append(p)
    open_leaves = []
    def walk(p):
        if p in unsat: return True
        if p not in descend or len(p) >= r: open_leaves.append(p); return False
        return all([walk(c) for c in kids(p)])              # a list, so every child is visited
    roots = [(t,) for t in range(len(tables))]
    for d in range(1, min(s0, r)): roots = [k for p in roots for k in kids(p)]
    closed = all([walk(p) for p in roots])
    used = set()
    def mark(p):
        if p in unsat: used.add(p); return
        if p in descend and len(p) < r:
            for c in kids(p): mark(c)
    for p in roots: mark(p)
    depth = {}
    for p in used: depth[len(p)] = depth.get(len(p), 0) + 1
    print(f'# lift6_audit {vs} r={r} cuts {"".join(sorted(cuts)) or "none"}{S.TAG}{" CONTROL (last unit negated)" if control else ""}: '
          f'{len(cnf)} clauses of base + cuts, {len(blocks)} models in {os.path.basename(lst)} '
          f'(sha256 {hashlib.sha256(open(lst, "rb").read()).hexdigest()[:16]}), {len(roots)} cubes at depth {s0}')
    print(f'{os.path.basename(led)}: {len(rows)} lines; sha matches: {ok["UNSAT"]} UNSAT, {ok["TIMEOUT"]} TIMEOUT, {ok["SAT"]} SAT; '
          f'{len(bad)} bad lines{": " + str(bad[:3]) if bad else ""}')
    print(f'UNSAT lines by number of blocking clauses in their formula: {dict(sorted(by_nm.items()))}; CPU on the matching lines {cpu / 3600:.2f} h')
    if sat: print(f'SAT lines (models the list lacked when they were written): {len(sat)}, of which {sum(p not in unsat for p in sat)} with no later UNSAT at the same cube')
    print(f'cover: {len(used)} certified leaves used (by depth {dict(sorted(depth.items()))}), {len(open_leaves)} cubes open'
          + (f', e.g. {open_leaves[:3]}' if open_leaves else ''))
    print(f'AUDIT {"CLOSED: the list is complete (every model of base + cuts is listed), given the lines are honest" if closed and not bad else "NOT closed"} [{time.time() - t0:.0f}s]')
