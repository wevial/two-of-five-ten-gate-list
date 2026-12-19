"""cut.py (2026-12-15): symmetry/redundancy cuts from consult 2026-12-14-th4-6-cut, re-derived from ONE canonical form so they compose
with split.py's base (order, first01, table clause, symin) and with everything that holds in every r-gate circuit (sym, distinct, allin,
elim, elim2, sem, semxor).

Usage:  cd research/circuits/sym6 && [SEM=1] [SPLIT=k] python3 -B cut.py <v> <r> <cuts> [cap s] [cube]
        cuts = comma list from {none, A, B, C, D, E, S, O}  (or 'all' = A,B,C,D,E,S,O)
        Without a cube the whole CNF is run (positive control at exact size: must be SAT; a SAT model is decoded and evaluated).

Canonical form C*. Gates are normal (f(0,0) = 0); a gate's table is (f01, f10, f11), its pair (j, k) with j < k, its key
(pair, rank(table)) with rank AND (0,0,1) = 0, (0,1,0) = 1, (1,0,0) = 2, OR (1,1,1) = 3, XOR (1,1,0) = 4 (the only non-degenerate
normal tables). depth(x) = 0, depth(g) = 1 + max(depth of its inputs); Psi(C) = sum over gates of depth(a) + depth(b) (Neon's).
Suppose f (fully symmetric) has a circuit of size r, and r is its exact size (for 0000111 at r = 12: r = 11 is certified UNSAT).
Among all r-gate circuits for f take those with least Psi; among those, over all relabelings of the inputs and all topological
listings, take one whose key sequence is lex-least. Relabeling and relisting preserve Psi and size, so every argument of
optimal_circuit.encode's docstring (order, first01, table, symin) goes through verbatim for C* (each compares C* with a relabeling
or relisting of itself); the rank there only needs rank(0,1,0) < rank(1,0,0), true here. sym, distinct, allin hold in every
minimum circuit, elim/elim2/sem/semxor in every r-gate circuit. So base holds at C*. The cuts below also hold at C*:

  A (Neon 1a): no gate reads (u, g_i) where g_i reads u (u any node). Else g_k = h(u, w), w = g_i's other input: rewire g_k to
     (u, w). If h is degenerate, or g_i loses its last reader, a smaller circuit exists (r exact). Else size r, same function,
     every depth weakly drops and gate k's operand depth sum drops by depth(g_i) - depth(w) > 0: Psi drops. Contradiction.
  B (Neon 1b): no gate reads (g_i, g_j) with pair(g_i) = pair(g_j) = (a, b). Rewire to (a, b): Psi drops, as in A.
  C (Neon 1c): a gate that reads a gate computes no function h(x_p, x_q) (h non-degenerate; normal gates make h normal).
     Rewire to (x_p, x_q): its operand depth sum drops to 0 from >= 1, Psi drops (old operands losing all readers: smaller circuit).
  D (Neon 2a, with this rank): every gate reading two inputs has min(rank t, rank t^T) >= rank(gate 1's table)
     (t^T = transposed table). Relabel its inputs to x0, x1 (either way round) and list it first: key 1 would drop.
  E (Neon 2b, generalised order): for gates i < j, if both inputs of j are < i (j was available at step i), then key(i) < key(j):
     pair(i) <= pair(j), and rank(i) < rank(j) if the pairs are equal. Greedy lex-least listing; keys are distinct because two
     gates with the same key compute the same function (excluded by distinct). Implies order.
  S (Neon 3a/3b generalised): for every pair of inputs a < b, swap x_a and x_b (f symmetric; Psi kept). Gate g's key changes iff
     g reads exactly one of x_a, x_b, or reads (x_a, x_b) with an asymmetric table. At the first gate whose key changes, it must
     not drop: it may not read x_b without x_a (then its pair becomes lex-smaller), nor read (x_a, x_b) with table (1,0,0).
     Implies symin and the table clause.

Astra's P* (sort inputs by fanout) is NOT included: it spends the same input relabelings as symin/S, so it is not sound jointly with
the base. Neon's 3a is symin itself; 3c is not encoded.
Every case is base + cut clauses (+ cube); CaDiCaL LRAT into lratcheck as in split.py. Ledger: cut_<v>_<r>[_sem].jsonl.
"""
import itertools, json, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import split as S
T = S.T; oc = S.oc

TABLES = {(0, 0, 1): 0, (0, 1, 0): 1, (1, 0, 0): 2, (1, 1, 1): 3, (1, 1, 0): 4}   # (f01, f10, f11) -> rank
TRANS = lambda t: (t[1], t[0], t[2])

def is_t(fb, g, t):
    """Literals whose conjunction says gate g has table t; returns the negated list (for use inside a clause)."""
    return [-fb[g, 0, 1] if t[0] else fb[g, 0, 1], -fb[g, 1, 0] if t[1] else fb[g, 1, 0], -fb[g, 1, 1] if t[2] else fb[g, 1, 1]]

def cut_cnf(n, r, sel, fb, cuts, nv):
    gates = list(range(n, n + r)); rows = 1 << n
    val = {(g, t): fb[g, 1, 1] + 1 + t for g in gates for t in range(rows)}
    for g in gates[:-1]: assert sel[g + 1, 0, 1] == fb[g, 1, 1] + rows + 1, 'variable layout changed'
    pairs = {g: list(itertools.combinations(range(g), 2)) for g in gates}
    out = []
    def fresh():
        nonlocal nv
        nv += 1; return nv
    if 'A' in cuts:
        for k in gates:
            for (u, i) in pairs[k]:
                if i < n: continue
                for p in pairs[i]:
                    if u in p: out.append([-sel[k, u, i], -sel[i, p[0], p[1]]])
    if 'B' in cuts:
        for k in gates:
            for (i, j) in pairs[k]:
                if i < n: continue
                for p in pairs[i]:
                    out.append([-sel[k, i, j], -sel[i, p[0], p[1]], -sel[j, p[0], p[1]]])
    if 'C' in cuts:
        for k in gates:
            for p, q in itertools.combinations(range(n), 2):
                for t in TABLES:
                    # table convention: fbit[i, p, q] = value when first operand = p, second = q (encode's lit_val loop)
                    hv = [{(0, 0): 0, (0, 1): t[0], (1, 0): t[1], (1, 1): t[2]}[((x >> p) & 1, (x >> q) & 1)] for x in range(rows)]
                    out.append([sel[k, p, q]] + [-val[k, x] if hv[x] else val[k, x] for x in range(rows)])
    if 'D' in cuts:
        g1 = n
        for k in gates[1:]:
            for p, q in itertools.combinations(range(n), 2):
                for t1, r1 in TABLES.items():
                    for tk, rk in TABLES.items():
                        if r1 > min(rk, TABLES[TRANS(tk)]):
                            out.append([-sel[k, p, q]] + is_t(fb, g1, t1) + is_t(fb, k, tk))
    if 'E' in cuts:
        for i in gates[:-1]:
            P = pairs[i]                        # lex-sorted (itertools.combinations order)
            G = {m: fresh() for m in range(1, len(P))}   # G[m]: index of pair(i) in P is >= m
            for m, (a, b) in enumerate(P):
                if m >= 1: out.append([-sel[i, a, b], G[m]])
            for m in range(2, len(P)): out.append([-G[m], G[m - 1]])
            for j in gates:
                if j <= i: continue
                for m, (a, b) in enumerate(P):   # pairs of j available at step i are exactly P
                    if m + 1 < len(P): out.append([-sel[j, a, b], -G[m + 1]])
                    for ti, ri in TABLES.items():
                        for tj, rj in TABLES.items():
                            if ri >= rj:
                                out.append([-sel[j, a, b], -sel[i, a, b]] + is_t(fb, i, ti) + is_t(fb, j, tj))
    if 'S' in cuts:
        for a, b in itertools.combinations(range(n), 2):
            brk = {g: fresh() for g in gates}
            Bp = {g: fresh() for g in gates}    # Bp[g] -> some gate before g breaks the (a, b) symmetry
            out.append([-Bp[n]])
            for g in gates[1:]: out.append([-Bp[g], Bp[g - 1], brk[g - 1]])
            for g in gates:
                out.append([-brk[g]] + [sel[g, p, q] for p, q in pairs[g] if a in (p, q) or b in (p, q)])
                out.append([-brk[g], -sel[g, a, b], fb[g, 0, 1], fb[g, 1, 0]])      # reads both: table asymmetric
                out.append([-brk[g], -sel[g, a, b], -fb[g, 0, 1], -fb[g, 1, 0]])
                for p, q in pairs[g]:           # bad(g): reads x_b without x_a, or (x_a, x_b) with table (1,0,0)
                    if b in (p, q) and a not in (p, q): out.append([-sel[g, p, q], Bp[g]])
                out.append([-sel[g, a, b], -fb[g, 0, 1], fb[g, 1, 0], fb[g, 1, 1], Bp[g]])
    return out, nv

if __name__ == '__main__':
    vs, r, cuts = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    if cuts == 'all': cuts = 'A,B,C,D,E,S'
    cuts = set(cuts.split(','))
    v = tuple(map(int, vs))
    cap = float(sys.argv[4]) if len(sys.argv) > 4 else None
    cube_i = int(sys.argv[5]) if len(sys.argv) > 5 else None
    n, cnf, f, sel, opts, raw = S.base(v, r)
    tgt = [oc.tt_of(n, lambda x: v[sum(x)])]
    _, sel2, fbit, outsel, neg = oc.encode(n, tgt, r, True, **opts)
    assert sel2 == sel
    nv = max(abs(l) for c in cnf for l in c)
    extra, _ = cut_cnf(n, r, sel, fbit, cuts, nv)
    cube = []
    if cube_i is not None:
        cs, _ = S.cubes(n, cnf, f, sel, int(os.environ.get('SPLIT', '2')))
        cube = [[l] for l in cs[cube_i]]
    t0 = time.time()
    rc, out, rt, sha, model = T.run(cnf + extra + cube, cap)
    st = 'UNSAT' if (rc == 20 and 'VERIFIED UNSAT' in out and rt) else ('SAT' if rc == 10 else ('TIMEOUT' if rc == 'TIMEOUT' else f'ERROR {rc} {out!r} {rt}'))
    e = dict(v=vs, r=r, cuts=','.join(sorted(cuts)), cube=cube_i, split=int(os.environ.get('SPLIT', '2')) if cube_i is not None else None,
             sem=S.SEM, status=st, sha=sha, nclauses=len(cnf) + len(extra), secs=round(time.time() - t0, 1), cap=cap,
             date=time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime()))
    if st == 'SAT':
        circ, outs = oc.decode(model, n, r, sel, fbit, outsel, neg, 1)
        e['circuit'] = repr((circ, outs)); e['evaluated'] = oc.matches(circ, outs, n, tgt)
        if not e['evaluated']: e['status'] = 'BAD_SAT'
    with open(os.path.join(HERE, f'cut_{vs}_{r}{S.TAG}.jsonl'), 'a') as F: F.write(json.dumps(e) + '\n')
    print(json.dumps(e), flush=True)
