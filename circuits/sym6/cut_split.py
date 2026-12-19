"""cut_split.py (2026-12-15): split.py's cubes, each run on base + cut.py's cuts. Usage:
    cd research/circuits/sym6 && SEM=1 python3 -B cut_split.py <v> <r> <cuts|all> <split> <jobs> <cap s>
Env PARENTS=p,q (split >= 3): run only the children of those split-(split-1) cubes (cut_cover.py checks coverage).
Ledger: cut_split_<v>_<r>[_sem]_<cuts>_s<split>.jsonl (one line per cube; certified cubes are skipped on rerun).
Coverage is split.py's (cubes over the first gate's table and gate input pairs, at-least-one clauses asserted present in base),
so "every cube UNSAT" means base + cuts UNSAT, i.e. (by cut.py's docstring) no r-gate circuit, provided r - 1 is certified UNSAT
(cuts A, B, C use that r is the exact size if a circuit exists). Prints a final line saying whether every cube is certified.
"""
import json, os, sys, time
from concurrent.futures import ProcessPoolExecutor, as_completed
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import split as S, cut as C
T, oc = S.T, S.oc

def setup(v, r, cuts, split):
    n, cnf, f, sel, opts, raw = S.base(v, r)
    _, sel2, fbit, outsel, neg = oc.encode(n, [oc.tt_of(n, lambda x: v[sum(x)])], r, True, **opts)
    assert sel2 == sel
    extra, _ = C.cut_cnf(n, r, sel, fbit, cuts, max(abs(l) for c in cnf for l in c))
    cs, _ = S.cubes(n, cnf, f, sel, split)
    return n, cnf + extra, cs, (sel, fbit, outsel, neg)

def work(a):
    v, r, cuts, split, i, cap = a
    n, cnf, cs, dec = setup(v, r, cuts, split)
    t0 = time.time()
    rc, out, rt, sha, model = T.run(cnf + [[l] for l in cs[i]], cap)
    st = 'UNSAT' if (rc == 20 and 'VERIFIED UNSAT' in out and rt) else ('SAT' if rc == 10 else ('TIMEOUT' if rc == 'TIMEOUT' else f'ERROR {rc} {out!r} {rt}'))
    e = dict(i=i, status=st, sha=sha, secs=round(time.time() - t0, 1), cap=cap, date=time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime()))
    if st == 'SAT':
        circ, outs = oc.decode(model, n, r, *dec, 1)
        e['circuit'] = repr((circ, outs)); e['evaluated'] = oc.matches(circ, outs, n, [oc.tt_of(n, lambda x: v[sum(x)])])
    return e

if __name__ == '__main__':
    vs, r, cuts, split, jobs, cap = sys.argv[1], int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), int(sys.argv[5]), float(sys.argv[6])
    v = tuple(map(int, vs)); cs_ = 'A,B,C,D,E,S' if cuts == 'all' else cuts; cut_set = set(cs_.split(','))
    led = os.path.join(HERE, f'cut_split_{vs}_{r}{S.TAG}_{cs_.replace(",", "")}_s{split}.jsonl')
    n, cnf, cs, _ = setup(v, r, cut_set, split)
    done = set(); tried = set()
    if os.path.exists(led):
        for l in open(led):
            e = json.loads(l)
            if e['status'] == 'UNSAT': done.add(e['i'])
            elif e['status'] == 'TIMEOUT' and e['cap'] >= cap: tried.add(e['i'])
    par = os.environ.get('PARENTS')   # split >= 3: only children of these split-(split-1) cubes; child i has parent i // K
    K = len(cs) // len(S.cubes(*S.base(v, r)[:4], split - 1)[0]) if split >= 3 else None
    todo = [i for i in range(len(cs)) if i not in done and i not in tried and (not par or i // K in set(map(int, par.split(','))))]
    print(f'# cut_split {vs} r={r} cuts {cs_} split {split}: {len(cs)} cubes, {len(done)} certified, running {len(todo)}, cap {cap}', flush=True)
    t0 = time.time(); sat = False
    with ProcessPoolExecutor(jobs) as ex:
        for fut in as_completed([ex.submit(work, (v, r, cut_set, split, i, cap)) for i in todo]):
            e = fut.result()
            with open(led, 'a') as F: F.write(json.dumps(e) + '\n')
            print(f'  cube {e["i"]}: {e["status"]} [{e["secs"]}s]', flush=True)
            if e['status'] == 'UNSAT': done.add(e['i'])
            if e['status'] == 'SAT': sat = True; print('# SAT:', e, flush=True)
    print(f'# {vs} r={r}: {"every cube certified UNSAT" if len(done) == len(cs) else f"NOT certified ({len(done)}/{len(cs)})"}'
          f'{" (a SAT cube exists)" if sat else ""} [{time.time() - t0:.0f}s wall]', flush=True)
