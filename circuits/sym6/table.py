"""table.py: exact B2 sizes of symmetric Boolean functions on n <= 6 inputs, by certified upward scans (TARGETS.md item 10).

Usage:  cd research/circuits/sym6 && [ONLY=v,v,..] python3 -B table.py <nmax> [timeout_per_r_seconds] [jobs] [nmin]   (lake build lratcheck first)

Resumable (2026-11-17): every finished (class, r) step is appended to ledger.jsonl beside this file (UNSAT = LRAT VERIFIED and
DIMACS round-trip ok; SAT = decoded circuit evaluated correct; TIMEOUT). At start the ledger is read: a class's certified lower
bound is the least r not refuted with all smaller r refuted, and it is exact if the ledger has a correct SAT at that r. Each
recorded UNSAT stays valid when bounds improve later, because each was refuted under elim bounds that were valid when used.
Classes of one n run in parallel (`jobs` workers; each is CaDiCaL + lratcheck, so jobs = 2 on 4 CPUs). TIMEOUT entries are
retried when the new cap is larger than the recorded one.

A symmetric f on n inputs is its value vector v = (v_0..v_n), v_w = f on inputs of weight w. Classes: v, reversed v (negate all
inputs), complemented v (negate the output) and both; all four have the same B2 size, since negations are free in B2. One
representative per class (the lexicographically least), nonconstant only.

For each class, r = 1, 2, ...: encode(n, [f], r, sym, order, allin, first01, distinct, symin [, elim, elim2]) and run CaDiCaL.
  UNSAT -> binary LRAT through a FIFO into research/lean's `lratcheck`; it must say VERIFIED UNSAT, else the class stops.
  SAT   -> the model is decoded (optimal_circuit.decode) and evaluated on all 2^n inputs (optimal_circuit.matches); that is the
           exact size, since every smaller r was refuted (upward-scan argument in optimal_circuit.encode's docstring).
  TIMEOUT -> the class stops with a certified lower bound "size >= r".
elim/elim2 use only sizes this run has already established (exact or lower bounds; a lower bound gives a weaker, valid bound):
restriction x_v = c is v[c:c+n], two inputs with a + b = s give v[s:s+n-1]; a constant restriction has size 0 (bound B = r,
vacuous). Classes are processed by increasing n, so the restrictions of an n-input class are settled before it, if at all.
Trusted: optimal_circuit.encode (Python) and its docstring's arguments; lratcheck's DIMACS parser (round-trip checked per CNF).
"""
import hashlib, json, os, subprocess, sys, tempfile, time, types
from concurrent.futures import ProcessPoolExecutor
sys.modules.setdefault('pysat', types.ModuleType('pysat'))
_s = types.ModuleType('pysat.solvers'); _s.Glucose4 = None; sys.modules.setdefault('pysat.solvers', _s)
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..'))
import optimal_circuit as oc

CADICAL = os.environ.get('CADICAL', '/cache/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical')   # env overrides: 2026-12-18, for the public package
CHECK = os.environ.get('LRATCHECK', os.path.join(HERE, '..', '..', 'lean', '.lake', 'build', 'bin', 'lratcheck'))
TMP = tempfile.mkdtemp(dir='/scratch' if os.path.isdir('/scratch') else None)
LEDGER = os.path.join(HERE, 'ledger.jsonl')

def canon(v):
    c = tuple(1 - x for x in v)
    return min(v, v[::-1], c, c[::-1])

SIZE = {}     # canon(v) -> (lower bound, exact?)

def lb(v):
    if len(set(v)) == 1: return 0
    e = SIZE.get(canon(v))
    return None if e is None else e[0]

def run(cnf, timeout):
    nv = max(abs(l) for c in cnf for l in c)
    text = f'p cnf {nv} {len(cnf)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cnf)
    tmp = tempfile.mkdtemp(dir=TMP)
    path = os.path.join(tmp, 'f.cnf'); open(path, 'w').write(text)
    dump = subprocess.run([CHECK, '--dump-cnf', path], capture_output=True, text=True).stdout
    norm = lambda s: [l.split() for l in s.splitlines() if l.strip() and not l.startswith('c')]
    rt = norm(dump) == norm(text)
    fifo = os.path.join(tmp, 'p.fifo'); os.mkfifo(fifo)
    chk = subprocess.Popen([CHECK, path, fifo], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    sol = subprocess.Popen([CADICAL, '-q', '--lrat=true', '--binary=true', path, fifo], stdout=subprocess.PIPE, text=True)
    try:
        so, _ = sol.communicate(timeout=timeout); rc = sol.returncode
    except subprocess.TimeoutExpired:
        sol.kill(); so, _ = sol.communicate(); rc = 'TIMEOUT'
    if chk.poll() is None:
        try: os.close(os.open(fifo, os.O_WRONLY | os.O_NONBLOCK))
        except OSError: pass
    if rc == 'TIMEOUT': chk.kill()
    out = chk.communicate()[0].strip(); os.remove(fifo); os.remove(path); os.rmdir(tmp)
    model = [int(x) for l in so.splitlines() if l.startswith('v') for x in l.split()[1:]] if rc == 10 else None
    return rc, out, rt, hashlib.sha256(text.encode()).hexdigest()[:16], model


def ledger_read():
    """canon class string -> {r: entry}; later entries for the same r override earlier ones (a TIMEOUT retried)."""
    L = {}
    if os.path.exists(LEDGER):
        for line in open(LEDGER):
            if line.strip():
                e = json.loads(line); L.setdefault(e['v'], {})[e['r']] = e
    return L

def state(entries):
    """(certified lower bound, exact?, cap of a TIMEOUT at that r or None) from one class's ledger entries."""
    r = 1
    while entries.get(r, {}).get('status') == 'UNSAT': r += 1
    e = entries.get(r)
    if e and e['status'] == 'SAT': return r, True, None
    return r, False, (e['cap'] if e and e['status'] == 'TIMEOUT' else None)

def solve(v, start, sizes, timeout):
    """Worker: scan r = start, start+1, ... for class v with elim bounds from `sizes`; append each step to the ledger."""
    SIZE.update(sizes); n = len(v) - 1; vs = ''.join(map(str, v))
    tgt = [oc.tt_of(n, lambda x, v=v: v[sum(x)])]
    sym_all = oc.fully_symmetric(n, tgt)
    t_cls = time.time()
    for r in range(start, 40):
        opts = dict(order=True, allin=True, first01=sym_all, distinct=oc.DISTINCT, symin=sym_all)
        r1 = [lb(v[c:c + n]) for c in (0, 1)]
        if None not in r1:
            opts['elim'] = tuple(max(r - x, 0) for x in r1)
            r2 = [lb(v[s:s + n - 1]) for s in (0, 1, 2)] if n >= 3 else [None]
            if None not in r2:
                opts['elim2'] = tuple(max(r - x, 0) for x in r2)
        cnf, sel, fbit, outsel, neg = oc.encode(n, tgt, r, True, **opts)
        t0 = time.time()
        rc, out, rt, sha, model = run(cnf, timeout)
        last = ','.join(f'{k}={val}' for k, val in opts.items() if val and k in ('elim', 'elim2')) or 'sym only'
        e = dict(v=vs, n=n, r=r, sha=sha, opts=last, secs=round(time.time() - t0, 1), cap=timeout,
                 date=time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime()))
        if rc == 20 and 'VERIFIED UNSAT' in out and rt: e['status'] = 'UNSAT'
        elif rc == 10:
            circ, outs = oc.decode(model, n, r, sel, fbit, outsel, neg, 1)
            e['status'] = 'SAT' if oc.matches(circ, outs, n, tgt) else 'BAD_SAT'
            if e['status'] == 'SAT': e['circuit'] = repr((circ, outs))
        elif rc == 'TIMEOUT': e['status'] = 'TIMEOUT'
        else: e['status'] = f'ERROR cadical {rc} lratcheck {out!r} roundtrip {rt}'
        with open(LEDGER, 'a') as f: f.write(json.dumps(e) + '\n')
        if e['status'] != 'UNSAT': break
    note = {'SAT': f'size {r} (circuit found and evaluated)', 'TIMEOUT': f'size >= {r} (r={r} timed out after {timeout:.0f}s)'}.get(
        e['status'], f'** r={r}: {e["status"]} **')
    return f'n={n} v={vs}: {note}  [{time.time() - t_cls:.1f}s this run; r<{r} all VERIFIED UNSAT; last opts {last}; sha256 of last CNF {sha}]'

def report(n, L):
    reps = sorted({canon(tuple((w >> i) & 1 for i in range(n + 1))) for w in range(1 << (n + 1))})
    return [v for v in reps if len(set(v)) > 1]

if __name__ == '__main__':
    NMAX = int(sys.argv[1]); TIMEOUT = float(sys.argv[2]) if len(sys.argv) > 2 else 60
    JOBS = int(sys.argv[3]) if len(sys.argv) > 3 else 1; NMIN = int(sys.argv[4]) if len(sys.argv) > 4 else 2
    ONLY = set(os.environ['ONLY'].split(',')) if os.environ.get('ONLY') else None   # run only these classes (others: ledger only)
    print(f'# table.py {NMAX} {TIMEOUT} {JOBS} {NMIN}: started {time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime())} UTC', flush=True)
    for n in range(2, NMAX + 1):
        L = ledger_read(); todo = []
        for v in report(n, L):
            vs = ''.join(map(str, v)); r, exact, cap = state(L.get(vs, {}))
            if r > 1 or exact: SIZE[v] = (r, exact)
            if ONLY and vs not in ONLY: continue
            if n >= NMIN and not exact and (cap is None or cap < TIMEOUT): todo.append((v, r))
            elif n >= NMIN: print(f'n={n} v={vs}: from ledger, size {"=" if exact else ">="} {r}', flush=True)
        if not todo: continue
        with ProcessPoolExecutor(JOBS) as ex:
            futs = [ex.submit(solve, v, r, dict(SIZE), TIMEOUT) for v, r in todo]
            for f in futs: print(f.result(), flush=True)
        L = ledger_read()
        for v, _ in todo:
            r, exact, _ = state(L.get(''.join(map(str, v)), {}))
            SIZE[v] = (r, exact)
    print('# done', time.strftime("%H:%M:%S", time.gmtime()), flush=True)
