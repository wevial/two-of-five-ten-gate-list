"""sem_probe.py: does adding sem (k = 1, 2, 3) and semxor to split.py's base formula make hard cubes easy? (2026-11-29)

Usage: cd research/circuits/sym6 && python3 -B sem_probe.py <v> <r> <split> <cap> i1,i2,...   (lake build lratcheck first)

Probe only: nothing here is written to any ledger. Each cube is split.py's cube i at that split, solved on
  split.py's base(v, r) CNF + optimal_circuit.encode's sem/semxor clauses + the cube's units,
through table.run (CaDiCaL LRAT into lratcheck), so an UNSAT here is a checked refutation of a *stronger* formula.
Bounds (all from certified lower bounds in ledger.jsonl, via table.lb):
  sem[k][s]  = r - lb(v[s : s + n - k + 1])     (f with k inputs fixed, s of them to 1; f symmetric)
  semxor     = r - lb(v[1 : n])                 (x_u := NOT x_v: x_u + x_v = 1, so f = v[1 + sum(rest)] on n - 2 inputs)
Soundness is encode's docstring argument (sem: #redundant on the rows of S = a <= r - size(f|S); semxor: the same on the
rows x_u != x_v, where a symmetric f depends only on the other n - 2 inputs). Trusted, as the rest of the encoder is.
"""
import os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import split as S
T, oc = S.T, S.oc

def sem_cnf(v, r, ks=(1, 2, 3), xor=True):
    n, cnf, f, sel, opts, raw = S.base(v, r)        # also fills T.SIZE from ledger.jsonl
    sem = {}
    for k in ks:
        bs = [T.lb(v[s:s + n - k + 1]) for s in range(k + 1)]
        if None not in bs: sem[k] = tuple(max(r - b, 0) for b in bs)
    o = dict(opts, sem=sem)
    if xor:
        b = T.lb(v[1:n])
        if b is not None: o['semxor'] = max(r - b, 0)
    cnf2, sel2, fbit, outsel, neg = oc.encode(n, [oc.tt_of(n, lambda x, v=v: v[sum(x)])], r, True, **o)
    assert sel2 == sel and fbit[n, 0, 1] == f[0]     # the sem clauses only add variables after the plain ones
    sem_cnf.dec = (sel2, fbit, outsel, neg)
    return n, cnf2 + [[-f[0], f[1], f[2]]], f, sel, o, cnf

if __name__ == '__main__':
    vs, r, split, cap = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
    v = tuple(map(int, vs))
    ids = [int(x) for x in sys.argv[5].split(',')]
    ks = tuple(int(x) for x in os.environ.get('KS', '1,2,3').split(',') if x)
    xor = os.environ.get('XOR', '1') == '1'
    n, cnf, f, sel, o, plain = sem_cnf(v, r, ks, xor)
    cs, _ = S.cubes(n, plain + [[-f[0], f[1], f[2]]], f, sel, split)
    print(f'# sem_probe {vs} r={r} split={split} cap={cap}: sem {o.get("sem")} semxor {o.get("semxor")}; '
          f'{len(cnf)} clauses (plain {len(plain) + 1}); {len(cs)} cubes', flush=True)
    for i in ids:
        t0 = time.time()
        rc, out, rt, sha, model = T.run(cnf + [[l] for l in cs[i]], cap)
        st = 'UNSAT' if (rc == 20 and 'VERIFIED UNSAT' in out and rt) else ('SAT' if rc == 10 else ('TIMEOUT' if rc == 'TIMEOUT' else f'ERROR {rc}'))
        print(f'cube {i}: {st} {time.time() - t0:.1f}s', flush=True)
