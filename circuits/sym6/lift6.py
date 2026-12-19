"""lift6.py (2026-12-17): the two-reader lift of ../mod3-7/lift/ (2026-12-02), for symmetric functions given by value vectors.

The argument (prose, not Lean; ../mod3-7/lift/README.md has the MOD3 form, refereed by three models; this form was refereed by
two on 2026-12-17, consults/2026-12-17-two-reader-lift/, both CORRECT, and the sentences marked [ref] are the three points both
asked to have written out). Let f be symmetric on n + 1 inputs with value vector w, c in {0, 1}, g = f restricted to x_v = c
(value vector w[c:c+n+1], the same for every v), s = size(g), and suppose w has two types (`two_types`; by lift6_steps.py
`vectors` that is: f is not a constant, an AND or OR of all inputs up to complements, or a parity). Then n >= 2, f and g depend on
every input, and neither is a constant or a signed input. Let C be a minimum circuit of f.
  1. An input x_v with k readers gives size(g) <= |C| - k: fix x_v = c; each reader becomes a function of one node and is
     removed, constants propagated; what stays computes g. So k <= |C| - s.
  2. Some input has two readers. C is minimum [ref], so its first gate reads two distinct inputs x_a, x_b. If it were the only
     reader of both, f would depend on (x_a, x_b) through one bit, so every window (w_t, w_t+1, w_t+2), as a function of
     x_a + x_b, would be a function of that bit: all non-constant windows would induce the same split of {00, 01, 10, 11}.
     With two types they do not. Hence |C| >= s + 2, which is (i). From here on |C| = s + 2, so every input has at most two
     readers and one of x_a, x_b, call it v, has exactly two: p (the first gate, reading (x_v, x_a)) and q.
  3. Fix x_v = c and delete p, q: the s gates left compute g, so they are a minimum circuit D, and neither p nor q may restrict
     to a constant (a reader in D would collapse too, or the output would be constant).
  4. So C is D with p and q spliced in: after a change of polarity, compensated in the readers and, if q is the output gate,
     in the output sign [ref], p = phi_p(x_v, x_a), q = phi_q(x_v, b') with phi(c, y) = y and phi depending on x_v (three
     tables for each c). If b' = p, q is a function of (x_v, x_a): let it read (x_v, x_a) with the composed table, which is
     again such a phi; p is still read after that, or s + 1 gates would do [ref]. Then b' = b is a node of D, every operand
     pin of D that reads a may read p instead (or q, if b = a), every pin that reads b may read q, and so may the output wire,
     in which case b is D's output gate.
  5. Input permutations of D carry splices to splices because f is symmetric [ref]; gate relistings do; complementing a gate
     u of D other than b commutes with the splice, and complementing b is undone by phi_q -> NOT phi_q(x, NOT y).
Hence: with the complete list of minimum circuits of g up to input order, gate order and polarity, f has size s + 2 iff some
splice computes f, and otherwise size(f) >= s + 3. The list's completeness here is CaDiCaL's word (pysat, no proof) until
`certify` has run on it: a study. lift6_steps.py checks steps 1 to 3 on every listed circuit.

Usage (cd research/circuits/sym6; SEM=1 as everywhere under the cuts):
  SEM=1 python3 -B lift6.py list <g> <r> <D,E,S|none> <depth> <jobs> <out.jsonl> [conflict budget per call]
        every model of split.py's base for (g, r) plus the named cuts of cut.py, cube by cube (first gate's table, then the pairs
        of the next depth-1 gates), each cube by blocking in one incremental solver per worker; a cube that exhausts the budget
        is split one gate deeper, and its children get four times the budget (to 16 times at most). Cubes run in a fixed random order. Resumable.
        SHARD=k/m in the environment runs only every m-th cube from k (and their children), for m machines at once on copies of the
        ledger; their new lines are appended to the one ledger afterwards. TODO=<file> runs only the cubes listed there (one JSON
        list per line) and their children. RELEASE=<dir>: when <dir>/release appears, the run cancels up to half of its cubes not
        yet started, writes them to <dir>/released.jsonl and deletes <dir>/release, for another machine to run with TODO. A
        cancelled cube is never written, so no cube is run twice; a resume of the merged ledger finds any cube that was dropped. Only D, E, S may be used: they choose a labelled copy of a circuit (cut.py's
        docstring); A, B, C rewire it and would lose circuits. Every leaf ends in its own UNSAT. A line's "s" is the worker's
        CPU time for the cube (lines written before 2026-12-17 11:15 UTC have wall time, on shared cores).
  SEM=1 python3 -B lift6.py splice <w> <c> <list.jsonl> [hits.json]     all splices of the listed circuits; those computing w
  SEM=1 python3 -B lift6.py classes <n> <list.jsonl>                    the list up to input order, gate order (canon)
  SEM=1 python3 -B lift6.py cross <w> <c> <list.jsonl> <direct.jsonl>   splices vs a direct list of w's minimum circuits, by canon
  SEM=1 python3 -B lift6.py same <n> <listA.jsonl> <listB.jsonl>        two lists of one function as sets of circuits up to canon
        (for a list made here against one from another encoder), with the control "one class removed from A"
  SEM=1 python3 -B lift6.py mirror <n> <wA> <listA.jsonl> <listB.jsonl>  A's circuits (computing wA) with every input negated compute
        wA reversed (each is evaluated); as sets up to canon they are compared with B, a list for the reversed vector
  SEM=1 python3 -B lift6.py untwin <m> <classes.json> <w>               the spliced circuits in a `splice ... hits.json` file plus
        those with q reading (x_v, p): by step 4 that is every minimum circuit of w
  SEM=1 python3 -B lift6.py sweep <n> <dir> [jobs] [maxr]    every class f on n + 1 inputs and both c: lists g's minimum circuits into
        <dir> (sizes from ledger.jsonl), splices, and compares "some splice computes f" with "size(f) = size(g) + 2" (ledger);
        where splices compute f, they are also compared as a set with f's own list of minimum circuits (canon).
  SEM=1 python3 -B lift6.py certify <g> <r> <D,E,S|none> <list.jsonl> <depth> <jobs> <cap s> <cert.jsonl>     (lake build lratcheck first)
        the list is complete iff  base + cuts + one blocking clause per listed model  is UNSAT. Certifies that cube by cube:
        CaDiCaL binary LRAT into lratcheck (table.run), a cube that times out is split one gate deeper; resumable; a SAT cube is
        a model the list lacks and is printed. Each line carries the sha of the exact DIMACS text.
        TREE=<the list's own ledger> in the environment (2026-12-18): split where the list split (a SPLIT line per such cube, written
        once, so later runs and checks need no TREE) and run the leaves cheapest first by the list's seconds; SAMPLE=m runs every
        m-th leaf of that order first; a cube the list has no finished line for is not run. Lines since 2026-12-18 also carry
        "cpu", the CPU seconds of CaDiCaL and lratcheck for the cube, and "nmod", the number of blocking clauses in its formula:
        NMOD=k takes the first k distinct models of the file only (a list still being appended to). An UNSAT with fewer blocking
        clauses stays UNSAT with more, so such a line still counts toward the complete list; its sha is that of the smaller formula.
"""
import itertools, json, os, sys, time
sys.path.insert(0, '/cache/pydeps')
import pysat.solvers as PS                      # the real pysat, before table.py installs its stub
from concurrent.futures import ProcessPoolExecutor, as_completed, wait, FIRST_COMPLETED
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import cut_split as CS
S, T, oc = CS.S, CS.T, CS.oc


def two_types(w):
    """Do the non-constant windows (w_t, w_t+1, w_t+2) induce at least two different splits of {00, 01, 10, 11}?"""
    kinds = set()
    for t in range(len(w) - 2):
        a, b, c = w[t:t + 3]
        if not (a == b == c):
            kinds.add((0, b ^ a, c ^ a))        # values at weight 0, 1, 2 up to complement: the split it induces
    return len(kinds) >= 2


# ---------------------------------------------------------------- list
_W = {}
def _init(v, r, cuts):
    n, cnf, _, (sel, fbit, outsel, neg) = CS.setup(v, r, cuts, 1)
    _W.update(n=n, r=r, sel=sel, fbit=fbit, outsel=outsel, neg=neg, tt=oc.tt_of(n, lambda x: v[sum(x)]),
              selvars=sorted(sel.values()), tabkey=sorted(fbit.values()) + sorted(neg.values()),
              solver=PS.Solver(name='cadical195', bootstrap_with=cnf))

def _cube(job):
    """Every model under the cube's units: one wiring at a time, and on a wiring every table and output sign. Each model is
    blocked for good (it is in the returned list); an exhausted wiring is blocked under the cube's units. Returns
    (path, done?, circuits, wirings, calls, CPU seconds of this worker); done = False if a call ran out of budget (the circuits found are kept)."""
    path, units, budget = job
    W = _W; s = W['solver']; n, r = W['n'], W['r']
    t0 = time.process_time(); calls = 0; circs = []; wirings = 0
    def solve(assume):
        nonlocal calls
        calls += 1
        if not budget: return s.solve(assumptions=assume)
        s.conf_budget(budget); return s.solve_limited(assumptions=assume, expect_interrupt=False)
    while True:
        res = solve(units)
        if res is None: return path, False, circs, wirings, calls, time.process_time() - t0
        if not res: break
        pos = {l for l in s.get_model() if l > 0}
        wir = [x for x in W['selvars'] if x in pos]
        assert len(wir) == r
        while True:
            circ, outs = oc.decode(sorted(pos), n, r, W['sel'], W['fbit'], W['outsel'], W['neg'], 1)
            assert oc.matches(circ, outs, n, [W['tt']]) and outs[0][0] == n + r - 1
            circs.append({'gates': [(j, k, t[0, 1], t[1, 0], t[1, 1]) for j, k, t in circ], 'neg': outs[0][1]})
            s.add_clause([-x for x in wir] + [(-x if x in pos else x) for x in W['tabkey']])
            res = solve(units + wir)
            if res is None: return path, False, circs, wirings, calls, time.process_time() - t0
            if not res: break
            pos = {l for l in s.get_model() if l > 0}
        s.add_clause([-u for u in units] + [-x for x in wir]); wirings += 1
    return path, True, circs, wirings, calls, time.process_time() - t0

def do_list(vs, r, cuts, s0, jobs, out, budget, quiet=False):
    v = tuple(map(int, vs)); n = len(v) - 1
    assert cuts <= set('DES'), 'only D, E, S keep every circuit up to relabelling and relisting'
    _, cnf, f, sel, opts, raw = S.base(v, r)
    tables = S.cubes(n, cnf, f, sel, 1)[0]
    present = {tuple(sorted(c)) for c in cnf if len(c) > 3}
    pairs = {}
    def P(g):
        if g not in pairs:
            pairs[g] = list(itertools.combinations(range(g), 2))
            assert tuple(sorted(sel[g, a, b] for a, b in pairs[g])) in present, f'gate {g} has no at-least-one clause'
        return pairs[g]
    def units(path):
        return list(tables[path[0]]) + [sel[n + d, *P(n + d)[j]] for d, j in enumerate(path[1:], 1)]
    kids = lambda path: [path + (j,) for j in range(len(P(n + len(path))))]
    done, split = set(), set()
    if os.path.exists(out):
        for l in open(out):
            e = json.loads(l); (done if e['done'] else split).add(tuple(e['cube']))
    s0 = min(s0, r)
    stack = [(t,) for t in range(len(tables))]
    for d in range(1, s0): stack = [k for p in stack for k in kids(p)]
    if os.environ.get('TODO'):          # TODO=file: only the cubes listed there and their children (2026-12-17, work handed over by RELEASE)
        assert not os.environ.get('SHARD'), 'TODO and SHARD are exclusive'
        stack = [tuple(json.loads(l)) for l in open(os.environ['TODO']) if l.strip()][::-1]
    todo = []
    while stack:
        p = stack.pop()
        if p in split: stack.extend(kids(p))
        elif p not in done: todo.append(p)
    import random
    random.Random(0).shuffle(todo)      # a fixed random order (since 2026-12-17 11:35), so that the rate of a partial run estimates the rest
    if os.environ.get('SHARD'):         # SHARD=k/m: this process takes every m-th cube from k, and the children of the ones it splits
        k, m = map(int, os.environ['SHARD'].split('/')); todo = todo[k::m]   # (2026-12-17, for three Colab machines at once)
    if not quiet:
        print(f'# list {vs} r={r} cuts {"".join(sorted(cuts)) or "none"}{S.TAG}: {len(cnf)} base clauses, depth {s0}, budget {budget or "none"}; '
              f'ledger has {len(done)} leaves, {len(split)} split cubes; {len(todo)} cubes to run', flush=True)
    t0 = time.time(); k = 0; handed = 0
    with ProcessPoolExecutor(jobs, initializer=_init, initargs=(v, r, cuts)) as ex, open(out, 'a') as fh:
        # the budget grows fourfold per level below the starting depth, to 16 times (since 2026-12-17 11:40): 500,000 conflicts are
        # about 45 CPU-s here, and a split costs more work than it saves (README 12-16 (4)), so deeper cubes get longer before splitting
        bud = lambda p: min(budget * 4 ** max(0, len(p) - s0), 16 * budget)
        sub = lambda p: ex.submit(_cube, (p, units(p), bud(p) if len(p) < r else 0))
        rel = os.environ.get('RELEASE')
        pending = {sub(p): p for p in todo}                 # future -> cube, in submission order (the last ones start last)
        while pending:
            got, _ = wait(pending, timeout=30 if rel else None, return_when=FIRST_COMPLETED)
            if rel and os.path.exists(rel + '/release'):
                gave = [pending.pop(f) for f in list(pending)[len(pending) // 2:][::-1] if f.cancel()]; handed += len(gave)
                with open(rel + '/released.tmp', 'w') as g: g.writelines(json.dumps(p) + '\n' for p in gave)
                os.replace(rel + '/released.tmp', rel + '/released.jsonl'); os.remove(rel + '/release')
                if not quiet: print(f'# released {len(gave)} cubes, {len(pending)} pending, {time.time() - t0:.0f}s', flush=True)
            for fu in got:
                del pending[fu]
                path, ok, circs, wir, calls, dt = fu.result()
                fh.write(json.dumps({'cube': path, 'done': ok, 'circuits': circs, 'wirings': wir, 'calls': calls, 's': round(dt, 2)}) + '\n')
                fh.flush(); k += 1
                if not ok: pending.update({sub(c): c for c in kids(path)})
                if not quiet and k % 500 == 0: print(f'# {k} cubes, {len(pending)} pending, {time.time() - t0:.0f}s', flush=True)
    L = [json.loads(l) for l in open(out)]
    uniq = {json.dumps(c) for e in L for c in e['circuits']}
    msg = (f'{vs} with {r} gates, cuts {"".join(sorted(cuts)) or "none"}{S.TAG}: {len(uniq)} models in {sum(1 for e in L if e["done"])} leaf cubes '
           f'({sum(1 for e in L if not e["done"])} split); '
           f'{f"{handed} cubes handed over (RELEASE), so this ledger alone is not the list" if handed else "its share complete (SHARD or TODO): merge the machines before reading it as the list" if os.environ.get("SHARD") or os.environ.get("TODO") else "list complete (every leaf ended UNSAT, solver-trusted)"}; '
           f'{sum(e["s"] for e in L) / 3600:.3f} CPU-h, slowest cube {max(e["s"] for e in L):.0f}s [{time.time() - t0:.0f}s wall this pass]')
    if not quiet: print(msg, flush=True)
    return len(uniq), msg

def circuits(path):
    seen = set()
    for line in open(path):
        for c in json.loads(line).get('circuits', []):       # (a split line of ../mod3-7/lift's ledgers has none)
            k = json.dumps(c)
            if k not in seen: seen.add(k); yield c


# ---------------------------------------------------------------- splice (as ../mod3-7/lift/lift.py, with c and w as parameters)
def gate(t00, t01, t10, t11, A, B, full):
    nA, nB = full & ~A, full & ~B
    return (nA & nB if t00 else 0) | (nA & B if t01 else 0) | (A & nB if t10 else 0) | (A & B if t11 else 0)

def PHI(c):
    """phi(x_v, y) as (t00, t01, t10, t11) with phi(c, y) = y and phi depending on x_v: phi(not c, y) is 0, 1 or NOT y."""
    return ({'y&~v': (0, 1, 0, 0), 'v|y': (0, 1, 1, 1), 'v^y': (0, 1, 1, 0)} if c == 0 else
            {'v&y': (0, 0, 0, 1), '~v|y': (1, 1, 0, 1), 'v=y': (1, 0, 0, 1)})

def build(n, gates, neg, a, b, ta, tb, choice):
    """The spliced circuit: gates (j, k, t00, t01, t10, t11) over inputs 0..n (v = n), node n + 1 + i the i-th gate; and neg."""
    r = len(gates); out, new = [], {i: i for i in range(n)}
    def add(j, k, t):
        out.append((j, k) + tuple(t)); return n + len(out)
    Pn = add(n, new[a], ta)
    Qn = add(n, new[b], tb) if b < n else None
    for g, (j, k, t01, t10, t11) in enumerate(gates):
        src = [(new[x], Pn, Qn)[choice.get((g, s), 0)] for s, x in ((0, j), (1, k))]
        new[n + g] = add(src[0], src[1], (0, t01, t10, t11))
        if n + g == b: Qn = add(n, new[b], tb)
    o = Qn if choice.get(('out', 0), 0) == 2 else new[n + r - 1]
    assert o == n + len(out), 'the output must be the last gate'
    return out, neg

def evaluate(m, gates, neg):
    """Truth table (as a bitmask over the 2^m rows) of a circuit in build()'s form, by its own code path."""
    rows = 1 << m; tt = 0
    for t in range(rows):
        val = [(t >> i) & 1 for i in range(m)]
        for j, k, t00, t01, t10, t11 in gates: val.append((t00, t01, t10, t11)[2 * val[j] + val[k]])
        tt |= (val[-1] ^ neg) << t
    return tt

def splice(ws, c, path, quiet=False):
    w = tuple(map(int, ws)); m = len(w) - 1; n = m - 1          # inputs of C: 0..n-1 as in D, and v = n
    rows = 1 << m; full = (1 << rows) - 1
    col = [sum(1 << t for t in range(rows) if (t >> i) & 1) for i in range(m)]
    target = sum(1 << t for t in range(rows) if w[bin(t).count('1')])
    v1 = col[n]; vc = v1 if c else full & ~v1
    phi = PHI(c); hits, nD, ncand, t0 = [], 0, 0, time.time()
    for D in circuits(path):
        gates, neg = D['gates'], D['neg']; r = len(gates); nD += 1
        readers = {}
        for g, (j, k, *_t) in enumerate(gates):
            readers.setdefault(j, []).append((g, 0)); readers.setdefault(k, []).append((g, 1))
        out_node = n + r - 1
        for a in range(n):
            for b in range(n + r):
                pins_a = readers.get(a, [])
                pins_b = (readers.get(b, []) + ([('out', 0)] if b == out_node else [])) if b != a else []
                for pa, pb in itertools.product(phi, phi):
                    opts_a = [(0, 1, 2) if b == a else (0, 1)] * len(pins_a)       # per pin: 0 = original source, 1 = p, 2 = q
                    opts_b = [(0, 2)] * len(pins_b)
                    for ch in itertools.product(*(opts_a + opts_b)):
                        if 1 not in ch or 2 not in ch: continue
                        ncand += 1
                        choice = dict(zip(pins_a + pins_b, ch))
                        val = col[:n] + [None] * r
                        Pv = gate(*phi[pa], v1, val[a], full)
                        Qv = gate(*phi[pb], v1, val[b], full) if b < n else None
                        for g, (j, k, t01, t10, t11) in enumerate(gates):
                            A = (val[j], Pv, Qv)[choice.get((g, 0), 0)]
                            B = (val[k], Pv, Qv)[choice.get((g, 1), 0)]
                            val[n + g] = gate(0, t01, t10, t11, A, B, full)
                            if n + g == b: Qv = gate(*phi[pb], v1, val[b], full)
                        o = Qv if choice.get(('out', 0), 0) == 2 else val[out_node]
                        if neg: o ^= full
                        assert (o ^ target) & vc == 0, 'the rows with x_v = c must agree with D: is the list for w[c:c+n+1]?'
                        if o == target:
                            circ = build(n, gates, neg, a, b, phi[pa], phi[pb], choice)
                            assert evaluate(m, *circ) == target, 'a hit that does not evaluate to the target'
                            hits.append({'D': nD - 1, 'a': a, 'b': b, 'p': pa, 'q': pb, 'circuit': circ})
    msg = (f'{ws[c:c + n + 1]} at {r if nD else "?"} gates -> {ws} with x_v = {c}: {nD} circuits, {ncand} splices tried, '
           f'{len(hits)} compute the target [{time.time() - t0:.0f}s]')
    if not quiet: print(msg, flush=True)
    return hits, msg


def canon(m, gates, neg):
    """A canonical form under input permutation, gate relisting and polarity (lift.py's): the lex-least greedy listing over
    all input permutations, after normalising every table to t(0,0) = 0."""
    flip, norm = [0] * m, []
    for j, k, t00, t01, t10, t11 in gates:
        t = {(x, y): (t00, t01, t10, t11)[2 * (x ^ flip[j]) + (y ^ flip[k])] for x in (0, 1) for y in (0, 1)}
        f = t[0, 0]
        norm.append((j, k, {key: val ^ f for key, val in t.items()})); flip.append(f)
    neg ^= flip[-1]
    best = None
    for perm in itertools.permutations(range(m)):
        new = dict(enumerate(perm)); left = set(range(len(norm))); seq = []
        while left:
            cnd = None
            for g in left:
                j, k, t = norm[g]
                if j in new and k in new:
                    x, y = new[j], new[k]
                    key = (x, y, t[0, 1], t[1, 0], t[1, 1]) if x < y else (y, x, t[1, 0], t[0, 1], t[1, 1])
                    if cnd is None or key < cnd[0]: cnd = (key, g)
            new[m + cnd[1]] = m + len(seq); seq.append(cnd[0]); left.remove(cnd[1])
            if best is not None and tuple(seq) > best[:len(seq)]: break
        else:
            if best is None or tuple(seq) < best: best = tuple(seq)
    return best, neg

def mirrored(m, C):
    """C with every input negated, the negations pushed into the tables of the gates that read inputs."""
    return [(j, k) + tuple((0, a, b, c)[2 * (x ^ (j < m)) + (y ^ (k < m))] for x in (0, 1) for y in (0, 1)) for j, k, a, b, c in C['gates']]

def truth(m, gates, neg):
    """The truth table (bit t = value on input t) of a circuit whose output is its last gate."""
    full = (1 << (1 << m)) - 1
    val = [sum(1 << t for t in range(1 << m) if t >> i & 1) for i in range(m)]
    for j, k, t00, t01, t10, t11 in gates: val.append(gate(t00, t01, t10, t11, val[j], val[k], full))
    return val[-1] ^ (full if neg else 0)

def twins(m, C):
    """Step 4's one rewiring. For an input v with exactly two readers p, q, where p reads (x_v, x_a), a an input, and q reads
    (x_v, p): q computes a function of (x_v, x_a), so let it read (x_v, x_a) with that table. Same size, same function at every
    node. Yields each such rewired circuit, as (gates with t00, neg). A minimum circuit of this shape is not itself a splice
    (in a splice q reads a node of D), but its rewiring is."""
    G = [(j, k, 0, x, y, z) for j, k, x, y, z in C['gates']]
    rd = {}
    for i, (j, k, *_t) in enumerate(G):
        rd.setdefault(j, []).append(i); rd.setdefault(k, []).append(i)
    for v in range(m):
        if len(rd.get(v, [])) != 2: continue
        for pi, qi in (rd[v], rd[v][::-1]):
            pj, pk, *pt = G[pi]; qj, qk, *qt = G[qi]
            a = pk if pj == v else pj
            if a >= m or {qj, qk} != {v, m + pi}: continue
            pv = lambda xv, xa: pt[2 * xv + xa] if pj == v else pt[2 * xa + xv]
            qv = lambda xv, pp: qt[2 * xv + pp] if qj == v else qt[2 * pp + xv]
            f = {(xv, xa): qv(xv, pv(xv, xa)) for xv in (0, 1) for xa in (0, 1)}
            lo, hi = min(v, a), max(v, a)
            t = [f[(x, y) if lo == v else (y, x)] for x in (0, 1) for y in (0, 1)]       # table over (node lo, node hi)
            H = list(G); H[qi] = (lo, hi, *t)
            yield relist(m, H, C['neg'])

def untwins(m, C):
    """The inverse of twins(): for an input v whose two readers p, q both read (x_v, x_a), a an input, let q read (x_v, p)
    instead, wherever q is a function of (x_v, p). Where p(x_v, .) is constant for one value of x_v the new table has a free
    entry; both completions are tried and degenerate tables dropped. Yields (gates with t00, neg). By steps 3 and 4 every
    minimum circuit of f is a splice or one of these, applied to a splice."""
    G = [(j, k, 0, x, y, z) for j, k, x, y, z in C['gates']]
    rd = {}
    for i, (j, k, *_t) in enumerate(G):
        rd.setdefault(j, []).append(i); rd.setdefault(k, []).append(i)
    for v in range(m):
        if len(rd.get(v, [])) != 2: continue
        for pi, qi in (rd[v], rd[v][::-1]):
            pj, pk, *pt = G[pi]; qj, qk, *qt = G[qi]
            if {pj, pk} != {qj, qk} or max(pj, pk) >= m: continue
            a = pk if pj == v else pj
            pv = lambda xv, xa: pt[2 * xv + xa] if pj == v else pt[2 * xa + xv]
            qv = lambda xv, xa: qt[2 * xv + xa] if qj == v else qt[2 * xa + xv]
            psi = {}; free = []; ok = True
            for xv in (0, 1):
                if pv(xv, 0) != pv(xv, 1):
                    for xa in (0, 1): psi[xv, pv(xv, xa)] = qv(xv, xa)
                elif qv(xv, 0) != qv(xv, 1): ok = False
                else: psi[xv, pv(xv, 0)] = qv(xv, 0); free.append((xv, 1 - pv(xv, 0)))
            if not ok: continue
            for fill in itertools.product((0, 1), repeat=len(free)):
                t = dict(psi); t.update(dict(zip(free, fill)))
                if t[0, 0] == t[0, 1] and t[1, 0] == t[1, 1]: continue          # does not depend on p
                if t[0, 0] == t[1, 0] and t[0, 1] == t[1, 1]: continue          # does not depend on x_v
                H = list(G); H[qi] = (v, m + pi, t[0, 0], t[0, 1], t[1, 0], t[1, 1])
                yield relist(m, H, C['neg'])

def relist(m, G, neg):
    """The same circuit with its gates in a topological order (the last gate stays the output if nothing reads it)."""
    left = list(range(len(G))); new = {i: i for i in range(m)}; out = []
    while left:
        i = next(i for i in left if G[i][0] in new and G[i][1] in new and (i != len(G) - 1 or len(left) == 1))
        j, k = new[G[i][0]], new[G[i][1]]; t = G[i][2:]
        out.append((j, k, *t) if j < k else (k, j, t[0], t[2], t[1], t[3])); new[m + i] = m + len(out) - 1; left.remove(i)
    return out, neg

def classes_of_list(n, path):
    return {canon(n, [(j, k, 0, a, b, c) for j, k, a, b, c in C['gates']], C['neg']) for C in circuits(path)}


# ---------------------------------------------------------------- certify: the list is complete, by LRAT
def blocks_of(n, sel, fbit, neg, path):
    """One clause per listed model: not (this wiring, these tables, this output sign)."""
    out = []
    for C in circuits(path):
        lits = []
        for i, (j, k, t01, t10, t11) in enumerate(C['gates']):
            lits.append(-sel[n + i, j, k])
            for pq, bit in (((0, 1), t01), ((1, 0), t10), ((1, 1), t11)):
                x = fbit[n + i, pq[0], pq[1]]; lits.append(-x if bit else x)
        lits.append(-neg[0] if C['neg'] else neg[0]); out.append(lits)
    return out

_C = {}
def _cinit(v, r, cuts, lst):
    n, cnf, _, (sel, fbit, outsel, neg) = CS.setup(v, r, cuts, 1)
    blocks = blocks_of(n, sel, fbit, neg, lst)[:int(os.environ.get('NMOD', 0)) or None]     # NMOD=k: the first k models of the file only
    _C.update(n=n, r=r, v=v, dec=(sel, fbit, outsel, neg), cnf=cnf + blocks, nmod=len(blocks))

def _ccube(job):
    import resource
    path, units, cap = job
    t0 = time.time(); u0 = resource.getrusage(resource.RUSAGE_CHILDREN)
    rc, out, rt, sha, model = T.run(_C['cnf'] + [[u] for u in units], cap)
    u1 = resource.getrusage(resource.RUSAGE_CHILDREN)       # CaDiCaL and both lratcheck runs are this worker's children, one cube at a time
    st = 'UNSAT' if (rc == 20 and 'VERIFIED UNSAT' in out and rt) else ('SAT' if rc == 10 else ('TIMEOUT' if rc == 'TIMEOUT' else f'ERROR {rc} {out!r} {rt}'))
    e = dict(cube=path, status=st, sha=sha, secs=round(time.time() - t0, 1), cpu=round(u1.ru_utime + u1.ru_stime - u0.ru_utime - u0.ru_stime, 1),
             cap=cap, nmod=_C['nmod'], date=time.strftime('%Y-%m-%d %H:%M:%S', time.gmtime()))
    if st == 'SAT':
        circ, outs = oc.decode(model, _C['n'], _C['r'], *_C['dec'], 1)
        e['circuit'] = {'gates': [(j, k, t[0, 1], t[1, 0], t[1, 1]) for j, k, t in circ], 'neg': outs[0][1]}
    return e

def certify(vs, r, cuts, lst, s0, jobs, cap, out):
    v = tuple(map(int, vs)); n = len(v) - 1
    _, cnf, f, sel, opts, raw = S.base(v, r)
    tables = S.cubes(n, cnf, f, sel, 1)[0]
    present = {tuple(sorted(c)) for c in cnf if len(c) > 3}
    pairs = {}
    def P(g):
        if g not in pairs:
            pairs[g] = list(itertools.combinations(range(g), 2))
            assert tuple(sorted(sel[g, a, b] for a, b in pairs[g])) in present, f'gate {g} has no at-least-one clause'
        return pairs[g]
    units = lambda path: list(tables[path[0]]) + [sel[n + d, *P(n + d)[j]] for d, j in enumerate(path[1:], 1)]
    kids = lambda path: [path + (j,) for j in range(len(P(n + len(path))))]
    unsat, timed, sat = set(), {}, []
    if os.path.exists(out):
        for l in open(out):
            e = json.loads(l); p = tuple(e['cube'])
            if e['status'] == 'UNSAT': unsat.add(p)
            elif e['status'] in ('TIMEOUT', 'SPLIT'): timed[p] = max(timed.get(p, 0), e['cap'])
            elif e['status'] == 'SAT': sat.append(e)
    cost = {}
    if os.environ.get('TREE'):          # TREE=<a `list` ledger of the same (g, r, cuts, depth)> (2026-12-18): split where the list split, without
        with open(out, 'a') as fh:      # waiting for a timeout, and run the leaves cheapest first by the list's CPU seconds. A SPLIT line is written
            for l in open(os.environ['TREE']):      # to the certificate's ledger once, so a later run or check needs no TREE. Coverage does not
                e = json.loads(l); p = tuple(e['cube'])         # depend on why a cube was split: gate n + len(p) has an at-least-one clause (P).
                if e['done']: cost[p] = e['s']
                elif len(p) < r and p not in timed and p not in unsat:
                    timed[p] = 10 ** 9
                    fh.write(json.dumps(dict(cube=p, status='SPLIT', secs=0, cap=10 ** 9, note='split taken from ' + os.path.basename(os.environ['TREE']))) + '\n')
    stack = [(t,) for t in range(len(tables))]
    for d in range(1, min(s0, r)): stack = [k for p in stack for k in kids(p)]
    todo = []
    while stack:
        p = stack.pop()
        if p in unsat: continue
        if timed.get(p, 0) >= cap and len(p) < r: stack.extend(kids(p))
        else: todo.append(p)
    import random
    random.Random(0).shuffle(todo)      # a fixed random order (2026-12-18), as in `list`; under TREE cheapest first, and with SAMPLE=m every
    if cost:                            # m-th cube of that order before the rest, so that the first minutes of a run see every size of cube
        left = [p for p in todo if not any(p[:i] in cost for i in range(1, len(p) + 1))]
        if left: print(f'# not run: {len(left)} cubes the list has not finished: {left[:5]}', flush=True)
        todo = [p for p in todo if p not in set(left)]
        todo.sort(key=lambda p: cost.get(p, 0))
        m = int(os.environ.get('SAMPLE', 0))
        if m: todo = todo[m // 2::m] + [p for i, p in enumerate(todo) if i % m != m // 2]
    nmod = min(sum(1 for _ in circuits(lst)), int(os.environ.get('NMOD', 0)) or 10 ** 9)
    print(f'# certify {vs} r={r} cuts {"".join(sorted(cuts)) or "none"}{S.TAG}: {len(cnf)} base clauses + {nmod} blocking clauses ({os.path.basename(lst)}); '
          f'depth {s0}, cap {cap}; ledger has {len(unsat)} UNSAT; {len(todo)} cubes to run', flush=True)
    t0 = time.time()
    with ProcessPoolExecutor(jobs, initializer=_cinit, initargs=(v, r, cuts, lst)) as ex, open(out, 'a') as fh:
        pending = set()
        for p in todo: pending.add(ex.submit(_ccube, (p, units(p), cap)))      # submitted, and so started, in todo's order
        while pending:
            fu = next(as_completed(pending)); pending.remove(fu)
            e = fu.result(); fh.write(json.dumps(e) + '\n'); fh.flush(); p = tuple(e['cube'])
            if e['status'] == 'UNSAT': unsat.add(p)
            elif e['status'] == 'SAT': sat.append(e); print('# SAT: a model the list lacks:', json.dumps(e), flush=True)
            elif e['status'] == 'TIMEOUT' and len(p) < r: timed[p] = cap; pending |= {ex.submit(_ccube, (c, units(c), cap)) for c in kids(p)}
            else: print('# NOT certified:', json.dumps(e)[:300], flush=True)
    def closed(p):
        return p in unsat or (p in timed and len(p) < r and all(closed(c) for c in kids(p)))
    roots = [(t,) for t in range(len(tables))]
    for d in range(1, min(s0, r)): roots = [k for p in roots for k in kids(p)]
    ok = all(closed(p) for p in roots) and not sat
    L = [json.loads(l) for l in open(out)]
    print(f'# {vs} r={r}: {"LIST COMPLETE: base + cuts + the " + str(nmod) + " blocking clauses is UNSAT, every cube LRAT-checked" if ok else "NOT certified" + (" (" + str(len(sat)) + " SAT cubes: models missing from the list)" if sat else "")}; '
          f'{len(unsat)} UNSAT cubes, {len(timed)} split; {sum(e["secs"] for e in L) / 3600:.3f} h of solver + check summed over cubes (wall, per worker), '
          f'{sum(e.get("cpu", 0) for e in L) / 3600:.3f} CPU-h on the lines that record it [{time.time() - t0:.0f}s wall this pass]', flush=True)


# ---------------------------------------------------------------- sweep: the lift against every known size one level down
def sizes():
    out = {}
    for vs, ent in T.ledger_read().items():
        lo, exact, _ = T.state(ent)
        if exact: out[tuple(map(int, vs))] = lo
    return out

def brackets6():
    """(lower, upper) for the six-input classes, from bracket6.out (written by bracket6.py from ledger.jsonl and the circuit files)."""
    out = {}
    for l in open(os.path.join(HERE, 'bracket6.out')):
        p = l.split()
        if len(p) >= 4 and len(p[0]) == 7 and p[2] == '..': out[tuple(map(int, p[0]))] = (int(p[1]), int(p[3]))
    return out

def sweep(n, d, jobs, maxr=99):
    """Rows with size(g) > maxr are skipped (their lists are the expensive ones). For n + 1 = 6 the sizes of f are brackets."""
    os.makedirs(d, exist_ok=True); SZ = sizes(); bad = 0; rows = 0; B6 = brackets6() if n + 1 == 6 else {}
    size = lambda v: SZ.get(T.canon(v))
    fs = sorted({T.canon(w) for w in itertools.product((0, 1), repeat=n + 2) if len(set(w)) > 1})
    print(f'# sweep {n} -> {n + 1} inputs{S.TAG}: {len(fs)} classes; lists with cuts D,E,S{"; only size(g) <= " + str(maxr) if maxr < 99 else ""}; f, c, g, size(g), size(f), '
          f'two types, models of g, splices tried, hits, verdict', flush=True)
    for w in fs:
        ws = ''.join(map(str, w)); lo, up = B6[w] if w in B6 else (size(w), size(w))
        for c in (0, 1):
            g = w[c:c + n + 1]; gs = ''.join(map(str, g))
            if len(set(g)) == 1: print(f'{ws} c={c}: g = {gs} constant, skipped'); continue
            sg = size(g); tt2 = two_types(w)
            if sg is None or lo is None: print(f'{ws} c={c}: g = {gs}: a size is not exact in the ledger, skipped'); continue
            if sg > maxr: print(f'{ws} c={c}: g = {gs}, size(g) = {sg} > {maxr}, skipped' + (f': its list would decide r = {lo}' if tt2 and sg + 2 == lo < up else '')); continue
            lst = os.path.join(d, f'list_{gs}_{sg}_DES.jsonl')
            nmod, _ = do_list(gs, sg, set('DES'), 2 if n < 5 else 3, jobs, lst, 0, quiet=True)
            hits, msg = splice(ws, c, lst, quiet=True)
            tried = msg.split(' splices tried')[0].split()[-1]
            sf = f'{lo}' if lo == up else f'{lo}..{up}'
            if not tt2: verdict = 'no two types: the lift does not apply' + ('' if not hits or up <= sg + 2 else '; BAD: a hit above the size')
            elif lo < up and sg + 2 == lo: verdict = f'OPEN CASE DECIDED (solver-trusted list): size(f) {"= " + str(lo) if hits else ">= " + str(lo + 1)}'
            else:
                ok = (len(hits) > 0) == (lo == up == sg + 2) and lo >= sg + 2
                verdict = 'ok' if ok else 'BAD'
                if ok and hits and n + 1 <= 5:        # the splices must be f's minimum circuits, up to step 4's rewiring
                    direct = os.path.join(d, f'list_{ws}_{lo}_DES.jsonl')
                    do_list(ws, lo, set('DES'), 3, jobs, direct, 0, quiet=True)
                    A = {canon(n + 1, *h['circuit']) for h in hits}; B = classes_of_list(n + 1, direct)
                    lone = [C for C in circuits(direct) if canon(n + 1, [(j, k, 0, x, y, z) for j, k, x, y, z in C['gates']], C['neg']) not in A]
                    nolift = sum(1 for C in lone if not any(canon(n + 1, *tw) in A for tw in twins(n + 1, C)))
                    verdict = (f'ok, and the {len(A)} spliced circuits are {"the" if A == B else "among the"} {len(B)} of the direct list'
                               + (f'; the other {len(B - A)} have a gate reading (x_v, p) and their rewirings are splices' if B - A else '')
                               if A <= B and not nolift else f'BAD: {len(A)} spliced circuits, {len(B)} direct, {len(A & B)} in both, {nolift} direct models with no spliced twin')
            bad += 'BAD' in verdict; rows += 1
            print(f'{ws} c={c}: g = {gs}, size(g) = {sg}, size(f) = {sf}, two types {tt2}, {nmod} models, {tried} splices, {len(hits)} hits: {verdict}', flush=True)
    print(f'# sweep {n} -> {n + 1}: {rows} rows, {bad} BAD', flush=True)


if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'list':
        cuts = set() if sys.argv[4] == 'none' else set(sys.argv[4].split(','))
        do_list(sys.argv[2], int(sys.argv[3]), cuts, int(sys.argv[5]), int(sys.argv[6]), sys.argv[7], int(sys.argv[8]) if len(sys.argv) > 8 else 0)
    elif cmd == 'splice':
        hits, _ = splice(sys.argv[2], int(sys.argv[3]), sys.argv[4])
        m = len(sys.argv[2]) - 1
        if hits:
            cl = sorted({canon(m, *h['circuit']) for h in hits})
            print(f'  {len(hits)} splices are {len(cl)} circuits up to input order, gate order and polarity', flush=True)
            if len(sys.argv) > 5: json.dump([{'gates': [list(g) for g in seq], 'neg': ng} for seq, ng in cl], open(sys.argv[5], 'w'))
    elif cmd == 'classes':
        n = int(sys.argv[2]); cl = classes_of_list(n, sys.argv[3])
        print(f'{sys.argv[3]}: {sum(1 for _ in circuits(sys.argv[3]))} models, {len(cl)} circuits up to input order, gate order and polarity')
    elif cmd == 'same':
        n = int(sys.argv[2]); A = classes_of_list(n, sys.argv[3]); B = classes_of_list(n, sys.argv[4])
        for f, X in ((sys.argv[3], A), (sys.argv[4], B)):
            print(f'{f}: {sum(1 for _ in circuits(f))} models, {len(X)} circuits up to input order, gate order and polarity')
        print(f'in both {len(A & B)}, only in the first {len(A - B)}, only in the second {len(B - A)}; sets equal: {A == B}')
        A2 = set(sorted(A)[1:])
        print(f'control, one circuit of the first removed: only in the second {len(B - A2)}; sets equal: {A2 == B}')
    elif cmd == 'mirror':
        n = int(sys.argv[2]); wa = tuple(map(int, sys.argv[3])); fa, fb = sys.argv[4], sys.argv[5]; t0 = time.time()
        tgt = lambda w: sum(1 << t for t in range(1 << n) if w[bin(t).count('1')])
        A = set(); na = 0
        for C in circuits(fa):
            na += 1
            assert truth(n, [(j, k, 0, a, b, c) for j, k, a, b, c in C['gates']], C['neg']) == tgt(wa), 'a circuit of A does not compute wA'
            M = mirrored(n, C)
            assert truth(n, M, C['neg']) == tgt(wa[::-1]), 'a mirrored circuit does not compute wA reversed'
            A.add(canon(n, M, C['neg']))
        nb = 0
        for C in circuits(fb):
            nb += 1
            assert truth(n, [(j, k, 0, a, b, c) for j, k, a, b, c in C['gates']], C['neg']) == tgt(wa[::-1]), 'a circuit of B does not compute wA reversed'
        B = classes_of_list(n, fb)
        print(f'{fa}: {na} models of {sys.argv[3]}, each evaluated; mirrored (every input negated) they compute {sys.argv[3][::-1]}, each evaluated: {len(A)} circuits up to input order, gate order and polarity')
        print(f'{fb}: {nb} models of {sys.argv[3][::-1]}, each evaluated: {len(B)} circuits up to input order, gate order and polarity')
        print(f'in both {len(A & B)}, only in the mirrored first {len(A - B)}, only in the second {len(B - A)}; sets equal: {A == B} [{time.time() - t0:.0f}s]')
        A2 = set(sorted(A)[1:])
        print(f'control, one circuit of the first removed: only in the second {len(B - A2)}; sets equal: {A2 == B}')
    elif cmd == 'untwin':
        m = int(sys.argv[2]); cl = json.load(open(sys.argv[3])); ws = sys.argv[4]
        w = tuple(map(int, ws)); target = sum(1 << t for t in range(1 << m) if w[bin(t).count('1')])
        A = {(tuple(tuple(g) for g in C['gates']), C['neg']) for C in cl}; new = set(); tried = 0
        for C in cl:
            assert evaluate(m, [(j, k, 0, x, y, z) for j, k, x, y, z in C['gates']], C['neg']) == target, 'a listed circuit does not compute w'
            for tw in untwins(m, C):
                tried += 1; assert evaluate(m, *tw) == target, 'an un-rewired circuit does not compute w'
                k = canon(m, *tw)
                if k not in A: new.add(k)
        print(f'{sys.argv[3]}: {len(A)} circuits for {ws}; {tried} un-rewirings (q made to read (x_v, p)), all computing {ws}; '
              f'{len(new)} circuits not in the file, so {len(A) + len(new)} up to input order, gate order and polarity')
    elif cmd == 'cross':
        ws, c = sys.argv[2], int(sys.argv[3]); m = len(ws) - 1
        hits, _ = splice(ws, c, sys.argv[4])
        A = {canon(m, *h['circuit']) for h in hits}; B = classes_of_list(m, sys.argv[5])
        print(f'  up to isomorphism: {len(A)} circuits from splices, {len(B)} from the direct list, {len(A & B)} in both; sets equal: {A == B}', flush=True)
    elif cmd == 'sweep':
        sweep(int(sys.argv[2]), sys.argv[3], int(sys.argv[4]) if len(sys.argv) > 4 else 1, int(sys.argv[5]) if len(sys.argv) > 5 else 99)
    elif cmd == 'certify':
        cuts = set() if sys.argv[4] == 'none' else set(sys.argv[4].split(','))
        certify(sys.argv[2], int(sys.argv[3]), cuts, sys.argv[5], int(sys.argv[6]), int(sys.argv[7]), float(sys.argv[8]), sys.argv[9])
