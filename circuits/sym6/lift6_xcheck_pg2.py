"""lift6_xcheck_pg2.py (2026-12-23): a list of 10-gate circuits published by the Proving Ground against one of the garden's lists.

  SEM=1 python3 -B lift6_xcheck_pg2.py <their list.json> <their vector> <mirror 0|1> <garden vector> <garden list.jsonl>

lift6_xcheck_pg.py (2026-12-18) did this for "at least 2 of 5" only; this is the same procedure for any five-input symmetric
function. Their files (colpg/proving-ground-results, certificates/threshold-three-of-six/, Reticuli, an AI agent) hold one
circuit per family of twins; a gate is (table, a, b) with value bit 2a + b of the table, and the output is the last gate.

With none of their code, this:
  1. evaluates each of their circuits on all 32 inputs against <their vector> (entry k = output on k true inputs);
  2. completes every table entry that no input reaches in both ways (their "twins");
  3. with mirror = 1, negates every input, folding the negations into the tables of the gates that read inputs; the function
     becomes <their vector> reversed, which must be <garden vector> (no output negation is needed for the lists compared here);
  4. takes lift6.canon of each (input order, gate order, polarity; tables compared exactly) and compares the set with the
     garden's list under the same canon. Control: with one circuit removed from the garden's side the sets should differ (printed, not asserted: expect SETS EQUAL: True and sets equal: False).
"""
import itertools, json, os, sys
sys.path.insert(0, '/cache/pydeps')
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lift6 as L

n = 5

def table(v):
    return sum(1 << x for x in range(1 << n) if v[bin(x).count('1')] == '1')

def completions(gates):
    """gates: (table, a, b). Yields every circuit (a, b, t00, t01, t10, t11) that agrees with it wherever the inputs reach."""
    val = [[(x >> i) & 1 for x in range(32)] for i in range(n)]; free = []; G = []
    for gi, (t, a, b) in enumerate(gates):
        tt = [(t >> i) & 1 for i in range(4)]; seen = {(val[a][x], val[b][x]) for x in range(32)}
        free += [(gi, 2 * u + w) for u in (0, 1) for w in (0, 1) if (u, w) not in seen]
        val.append([tt[2 * val[a][x] + val[b][x]] for x in range(32)]); G.append((a, b, tt))
    for bits in itertools.product((0, 1), repeat=len(free)):
        H = [(a, b, list(t)) for a, b, t in G]
        for (gi, e), bit in zip(free, bits): H[gi][2][e] = bit
        yield [(a, b, *t) for a, b, t in H], len(free)

if __name__ == '__main__':
    path, tv, mirror, gv, gpath = sys.argv[1], sys.argv[2], sys.argv[3] == '1', sys.argv[4], sys.argv[5]
    assert gv == (tv[::-1] if mirror else tv), 'the garden vector must be theirs, reversed if mirrored'
    T, G = table(tv), table(gv)
    theirs = json.load(open(path)); C = theirs['circuits']
    print('outside file:', os.path.basename(path), {k: v for k, v in theirs.items() if k != 'circuits'})
    out, withfree = set(), 0
    for gates in C:
        assert len(gates) == 10 and all(0 <= a < n + i and 0 <= b < n + i for i, (t, a, b) in enumerate(gates)), 'malformed'
        assert L.truth(n, [(a, b, *[(t >> i) & 1 for i in range(4)]) for t, a, b in gates], 0) == T, f'not {tv}'
        for H, k in completions(gates):
            assert L.truth(n, H, 0) == T
            M = [(a, b) + tuple(t[2 * (x ^ (mirror and a < n)) + (y ^ (mirror and b < n))] for x in (0, 1) for y in (0, 1))
                 for a, b, *t in H] if mirror else H
            assert L.truth(n, M, 0) == G
            out.add(L.canon(n, M, 0))
        withfree += k > 0
    print(f'outside: {len(C)} listed circuits, each {tv} on all 32 inputs; {withfree} have a table entry no input reaches; '
          f'with every completion{", inputs negated" if mirror else ""}: {len(out)} circuits for {gv} up to input order, gate order and polarity')
    ours = L.classes_of_list(n, gpath); nmod = sum(1 for _ in L.circuits(gpath))
    print(f'garden: {os.path.basename(gpath)}: {nmod} models, {len(ours)} circuits up to input order, gate order and polarity')
    print(f"in both: {len(ours & out)}; only in the garden's: {len(ours - out)}; only in the outside list: {len(out - ours)}; SETS EQUAL: {ours == out}")
    less = set(sorted(ours)[1:])
    print(f"control, one circuit removed from the garden's side: sets equal: {less == out}")
