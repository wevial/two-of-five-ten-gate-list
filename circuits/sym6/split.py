"""split.py: one hard UNSAT step of table.py (class v, r gates), split into cubes and certified piecewise (TARGETS.md item 10).

Usage:  cd research/circuits/sym6 && python3 -B split.py <v> <r> [jobs] [split] [cube_timeout_s]     (lake build lratcheck first)
        v = value vector, e.g. 000010 (EX^1_5 up to negations); split = 1 (first gate's table), 2 (also gate n+1's input pair) 3, 4, ... (also gates n+2, n+3, ...;
        descendants of cubes certified at a coarser split, in split_<v>_<r>_s<k>.jsonl, count as covered; env PARENTS=0,1,5 restricts a run
        to children of those split-(split-1) cubes).

Base formula: exactly table.py's CNF for (v, r) (same encode options, elim/elim2 from sizes certified in ledger.jsonl), plus
cubes.py's table clause NOT(f01, f10, f11) = (1, 0, 0) for the first gate. That clause is sound jointly with order, first01 and
symin by the canonical-listing argument in optimal_circuit.encode's docstring (paragraph "symin", item "table").
Cubes: the assignments of the first gate's three table bits that no base clause over those bits alone falsifies (coverage
checked mechanically, as cubes.cubes_cover), times (split 2) the input-pair selectors of gate n+1, whose at-least-one clause is
checked to be literally in the base formula. So "every cube UNSAT" means "the base is UNSAT" by resolution on clauses present.
Each cube: CaDiCaL binary LRAT through a FIFO into lratcheck (table.run), on base + the cube's unit clauses; DIMACS round-trip
checked. Ledger: split_<v>_<r>_s<split>.jsonl beside this file, one line per finished cube; certified cubes are skipped on rerun.
When every cube is certified, a line with status UNSAT is appended to ledger.jsonl for (v, r), carrying the base CNF's sha256
and the split ledger's name, so table.py resumes past r.
"""
import hashlib, itertools, json, os, sys, time
from concurrent.futures import ProcessPoolExecutor, as_completed
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import table as T
oc = T.oc

def base(v, r):
    L = T.ledger_read()
    for vs, ent in L.items():
        lo, exact, _ = T.state(ent)
        if lo > 1 or exact: T.SIZE[tuple(map(int, vs))] = (lo, exact)
    n = len(v) - 1
    tgt = [oc.tt_of(n, lambda x, v=v: v[sum(x)])]
    sym_all = oc.fully_symmetric(n, tgt)
    assert sym_all
    opts = dict(order=True, allin=True, first01=True, distinct=oc.DISTINCT, symin=True)
    r1 = [T.lb(v[c:c + n]) for c in (0, 1)]
    if None not in r1:
        opts['elim'] = tuple(max(r - x, 0) for x in r1)
        r2 = [T.lb(v[s:s + n - 1]) for s in (0, 1, 2)]
        if None not in r2: opts['elim2'] = tuple(max(r - x, 0) for x in r2)
    cnf, sel, fbit, outsel, neg = oc.encode(n, tgt, r, True, **opts)
    if SEM:   # 2026-11-29: add sem (k = 1, 2, 3) and semxor; see sem_probe.py for the bounds and their soundness argument
        plain = cnf
        sem = {}
        for k in (1, 2, 3):
            bs = [T.lb(v[s:s + n - k + 1]) for s in range(k + 1)]
            if None not in bs: sem[k] = tuple(max(r - b, 0) for b in bs)
        opts = dict(opts, sem=sem)
        b = T.lb(v[1:n])
        if b is not None: opts['semxor'] = max(r - b, 0)
        cnf, sel2, fbit2, outsel, neg = oc.encode(n, tgt, r, True, **opts)
        assert sel2 == sel and fbit2 == fbit
        ps = {tuple(c) for c in cnf}
        assert all(tuple(c) in ps for c in plain), 'sem CNF is not a superset of the plain CNF'
    f = [fbit[n, 0, 1], fbit[n, 1, 0], fbit[n, 1, 1]]
    return n, cnf + [[-f[0], f[1], f[2]]], f, sel, opts, cnf

SEM = os.environ.get('SEM') == '1'
TAG = '_sem' if SEM else ''

def certified(vs, r, lvl):
    """Cube indices certified UNSAT at split lvl. Under SEM the plain ledger counts too: the sem CNF contains every plain
    clause (asserted in base), so plain + cube UNSAT implies sem + cube UNSAT; the cube lists are identical (asserted in main)."""
    out = set()
    for tag in ({'', TAG}):
        p = os.path.join(HERE, f'split_{vs}_{r}{tag}_s{lvl}.jsonl')
        if os.path.exists(p): out |= {json.loads(l)['i'] for l in open(p) if json.loads(l)['status'] == 'UNSAT'}
    return out

def cubes(n, cnf, f, sel, split):
    fs = set(f) | {-x for x in f}
    local = [c for c in cnf if all(l in fs for l in c)]
    cs = []
    for bits in itertools.product((0, 1), repeat=3):
        a = {x if b else -x for x, b in zip(f, bits)}
        if all(any(l in a for l in c) for c in local):
            cs.append([x if b else -x for x, b in zip(f, bits)])
    if split >= 2:
        pairs = [sel[n + 1, j, k] for j, k in itertools.combinations(range(n + 1), 2)]
        assert sorted(pairs) in (sorted(c) for c in cnf), 'gate n+1 has no at-least-one clause'
        cs = [c + [s] for c in cs for s in pairs]
    for g in range(2, split):   # split g+1: gate n+g's input pair; children of split-g cube p are p*K .. p*K+K-1, K = C(n+g, 2)
        pg = [sel[n + g, j, k] for j, k in itertools.combinations(range(n + g), 2)]
        assert sorted(pg) in (sorted(c) for c in cnf), f'gate n+{g} has no at-least-one clause'
        cs = [c + [s] for c in cs for s in pg]
    return cs, len(local)

def work(args):
    v, r, i, cube, timeout = args
    n, cnf, f, sel, opts, raw = base(v, r)
    fbit, outsel, neg = oc.encode(n, [oc.tt_of(n, lambda x, v=v: v[sum(x)])], r, True, **opts)[2:]
    t0 = time.time()
    rc, out, rt, sha, model = T.run(cnf + [[l] for l in cube], timeout)
    st = 'UNSAT' if (rc == 20 and 'VERIFIED UNSAT' in out and rt) else ('SAT' if rc == 10 else ('TIMEOUT' if rc == 'TIMEOUT' else f'ERROR {rc} {out!r} {rt}'))
    e = dict(i=i, cube=cube, status=st, sha=sha, secs=round(time.time() - t0, 1), cap=timeout,
             date=time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime()))
    if st == 'SAT':      # a model of base + cube is a model of table.py's CNF: decode it and evaluate on all inputs
        tgt = [oc.tt_of(n, lambda x, v=v: v[sum(x)])]
        circ, outs = oc.decode(model, n, r, sel, fbit, outsel, neg, 1)
        if oc.matches(circ, outs, n, tgt): e['circuit'] = repr((circ, outs))
        else: e['status'] = 'BAD_SAT'
    return e

if __name__ == '__main__':
    vs, r = sys.argv[1], int(sys.argv[2]); v = tuple(map(int, vs))
    jobs = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    split = int(sys.argv[4]) if len(sys.argv) > 4 else 2
    timeout = float(sys.argv[5]) if len(sys.argv) > 5 else None
    n, cnf, f, sel, opts, raw = base(v, r)
    cs, nloc = cubes(n, cnf, f, sel, split)
    nv = max(abs(l) for c in raw for l in c)
    raw_sha = hashlib.sha256((f'p cnf {nv} {len(raw)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in raw)).encode()).hexdigest()[:16]
    led = os.path.join(HERE, f'split_{vs}_{r}{TAG}_s{split}.jsonl')
    if SEM:   # the cube list must be the plain one, index for index, for certified() to transfer plain certificates
        SEM = False; n0, cnf0, f0, sel0, _, _ = base(v, r); SEM = True
        for lvl in range(1, split + 1): assert cubes(n0, cnf0, f0, sel0, lvl)[0] == cubes(n, cnf, f, sel, lvl)[0]
    done, tried = certified(vs, r, split), set()
    if os.path.exists(led):
        for line in open(led):
            e = json.loads(line)
            if e['status'] == 'UNSAT': done.add(e['i'])
            elif e['status'] == 'TIMEOUT' and timeout is not None and e.get('cap') is not None and e['cap'] >= timeout:
                tried.add(e['i'])   # CaDiCaL is deterministic: rerunning at a cap <= one already exhausted only repeats the timeout
    tried -= done
    par =os.environ.get('PARENTS')   # optional (split >= 3): restrict this run to these split-(split-1) parents (comma list)
    par = set(map(int, par.split(','))) if par else None
    if split >= 3:   # a cube certified at any coarser split needs no descendants: count them all as covered
        mult, covered = 1, set()
        for lvl in range(split - 1, 1, -1):
            K = len(cubes(n, cnf, f, sel, lvl + 1)[0]) // len(cubes(n, cnf, f, sel, lvl)[0]); mult *= K
            dl = certified(vs, r, lvl)
            covered |= {p * mult + q for p in dl for q in range(mult)}
            print(f'# split {split}: {len(dl)} split-{lvl} cubes certified, each covering {mult} split-{split} cubes', flush=True)
        Kl = len(cs) // len(cubes(n, cnf, f, sel, split - 1)[0])
        assert [c[:-1] for c in cs[::Kl]] == cubes(n, cnf, f, sel, split - 1)[0]
        todo = [i for i in range(len(cs)) if i not in done and i not in covered and i not in tried and (par is None or i // Kl in par)]
        done |= covered
    else:
        todo = [i for i in range(len(cs)) if i not in done and i not in tried]
    print(f'# split.py {vs} r={r}: opts {opts}; table.py CNF sha256 {raw_sha}; {len(cs)} cubes ({nloc} local table clauses); '
          f'{len(done)} certified in ledger; {len(tried)} skipped (timed out at cap >= {timeout}); running {len(todo)} with {jobs} jobs, cap {timeout}', flush=True)
    t0 = time.time()
    with ProcessPoolExecutor(jobs) as ex:
        for fut in as_completed([ex.submit(work, (v, r, i, cs[i], timeout)) for i in todo]):
            e = fut.result()
            with open(led, 'a') as F: F.write(json.dumps(e) + '\n')
            print(f'  cube {e["i"]} {e["cube"]}: {e["status"]} [{e["secs"]}s] sha {e["sha"]}', flush=True)
            if e['status'] == 'UNSAT': done.add(e['i'])
            if e['status'] == 'SAT':     # an evaluated r-gate circuit: the class has size <= r; record it and stop
                with open(T.LEDGER, 'a') as F:
                    F.write(json.dumps(dict(v=vs, n=n, r=r, sha=raw_sha, opts=str(opts), secs=e['secs'], cap=None, date=e['date'],
                                            status='SAT', circuit=e['circuit'], via=os.path.basename(led))) + '\n')
                print(f'# {vs} r={r}: SAT, circuit evaluated correct on all inputs (cube {e["i"]}); stopping', flush=True)
                mine = set(ex._processes)   # kill only this pool's solvers (2026-11-18: pkill -x cadical also killed another class's run)
                for d in os.listdir('/proc'):
                    try:
                        if d.isdigit() and int(open(f'/proc/{d}/stat').read().rsplit(')', 1)[1].split()[1]) in mine: os.kill(int(d), 9)
                    except (OSError, ValueError, IndexError): pass
                for p in list(ex._processes.values()): p.kill()
                os._exit(0)
    ok = len(done) == len(cs)
    print(f'# {vs} r={r}: {"UNSAT, every cube certified" if ok else f"NOT certified ({len(done)}/{len(cs)})"} [{time.time() - t0:.0f}s wall]', flush=True)
    if ok:
        with open(T.LEDGER, 'a') as F:
            F.write(json.dumps(dict(v=vs, n=n, r=r, sha=raw_sha, opts=str(opts), secs=round(time.time() - t0, 1), cap=None,
                                    date=time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime()), status='UNSAT',
                                    via=os.path.basename(led))) + '\n')
