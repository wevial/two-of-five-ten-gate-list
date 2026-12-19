"""lift6_recheck.py (2026-12-18): re-solve leaves of a `lift6.py certify` ledger and re-check their LRAT proofs.

Usage:  cd research/circuits/sym6 && SEM=1 python3 -B lift6_recheck.py <g> <r> <D,E,S|none> <list.jsonl> <depth> <cert.jsonl> <which> [jobs] [cap s]
        which: all | sample:K:SEED (K leaves drawn with that seed) | cheapest:K | dearest:K (by recorded CPU)

lift6_audit.py ties every UNSAT line to a formula this checkout builds and checks that the leaves cover the search, but it
trusts that each line's `VERIFIED UNSAT` was really printed by lratcheck. This script removes that trust for the leaves it
runs: for each certified leaf the audit uses, it rebuilds the formula (base + cuts + the first `nmod` blocking clauses + the
cube's units), checks that its sha256 prefix equals the ledger's, then hands it to CaDiCaL with binary LRAT piped into
lratcheck (table.run, the same call `certify` made) and requires `VERIFIED UNSAT` and the DIMACS round trip.
`all` re-checks the whole certificate (about 21 CPU-h for 000011 at 10 gates).
"""
import hashlib, itertools, json, os, random, sys, time
from concurrent.futures import ProcessPoolExecutor
sys.path.insert(0, '/cache/pydeps')
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import lift6 as L
CS, S, T = L.CS, L.S, L.T

_F = {}
def _init(cnf, blocks):
    _F.update(cnf=cnf, blocks=blocks)

def _one(job):
    path, nm, units, sha, cap = job
    rc, out, rt, got, _ = T.run(_F['cnf'] + _F['blocks'][:nm] + [[u] for u in units], cap)
    ok = rc == 20 and 'VERIFIED UNSAT' in out and rt and got == sha
    return path, ok, f'rc {rc}, lratcheck {out[-60:]!r}, round trip {rt}, sha {got}'

if __name__ == '__main__':
    vs, r, cutarg, lst, s0, led, which = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4], int(sys.argv[5]), sys.argv[6], sys.argv[7]
    jobs = int(sys.argv[8]) if len(sys.argv) > 8 else 1
    cap = int(sys.argv[9]) if len(sys.argv) > 9 else 7200
    v = tuple(map(int, vs)); cuts = set() if cutarg == 'none' else set(cutarg.split(','))
    t0 = time.time()
    n, cnf, _, (sel, fbit, outsel, neg) = CS.setup(v, r, cuts, 1)
    bn, bcnf, bf, bsel, _, _ = S.base(v, r)
    assert bn == n and bsel == sel
    tables = S.cubes(n, bcnf, bf, bsel, 1)[0]
    blocks = L.blocks_of(n, sel, fbit, neg, lst)
    nv = max(abs(l) for c in cnf + blocks for l in c)
    pair = lambda g, j: list(itertools.combinations(range(g), 2))[j]
    units_of = lambda p: list(tables[p[0]]) + [sel[(n + d,) + pair(n + d, j)] for d, j in enumerate(p[1:], 1)]
    def sha_of(nm, units):
        cl = cnf + blocks[:nm] + [[u] for u in units]
        text = f'p cnf {max(abs(l) for c in cl for l in c)} {len(cl)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cl)
        return hashlib.sha256(text.encode()).hexdigest()[:16]
    leaves = {}
    for l in open(led):
        e = json.loads(l)
        if e['status'] == 'UNSAT': leaves[tuple(e['cube'])] = e
    pick = sorted(leaves)
    if which != 'all':
        kind, k, *seed = which.split(':'); k = int(k)
        if kind == 'sample': pick = random.Random(int(seed[0])).sample(pick, min(k, len(pick)))
        elif kind == 'cheapest': pick = sorted(pick, key=lambda p: leaves[p].get('cpu', 0))[:k]
        elif kind == 'dearest': pick = sorted(pick, key=lambda p: -leaves[p].get('cpu', 0))[:k]
        else: sys.exit(f'unknown selection {which!r}')
    todo = []
    for p in pick:
        e = leaves[p]; nm = e.get('nmod', len(blocks)); u = units_of(p)
        assert all(abs(x) <= nv for x in u)
        if sha_of(nm, u) != e['sha']: sys.exit(f'FAILED: leaf {list(p)}: the rebuilt formula does not match the ledger sha')
        todo.append((p, nm, u, e['sha'], cap))
    rec = sum(leaves[p].get('cpu', 0) for p in pick)
    print(f'# lift6_recheck {vs} r={r} {which}: {len(todo)} of {len(leaves)} UNSAT leaves, every rebuilt formula matches its ledger sha; '
          f'recorded CPU of these {rec / 3600:.2f} h; {jobs} jobs, cap {cap} s', flush=True)
    bad = 0
    with ProcessPoolExecutor(jobs, initializer=_init, initargs=(cnf, blocks)) as ex:
        for i, (p, ok, note) in enumerate(ex.map(_one, todo), 1):
            if not ok: bad += 1
            print(f'{i}/{len(todo)} {list(p)}: {"VERIFIED UNSAT" if ok else "FAILED " + note}', flush=True)
    print(f'RECHECK {"PASSED" if not bad else "FAILED"}: {len(todo) - bad} of {len(todo)} leaves re-solved and their LRAT proofs '
          f'accepted by lratcheck [{time.time() - t0:.0f}s]')
    sys.exit(1 if bad else 0)
