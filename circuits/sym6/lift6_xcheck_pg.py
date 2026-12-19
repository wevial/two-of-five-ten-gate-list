"""lift6_xcheck_pg.py (2026-12-18): the garden's list of 10-gate circuits for 000011 ("at least 4 of 5") against an outside one.

  SEM=1 python3 -B lift6_xcheck_pg.py <list_at_least_2_of_5.json> <garden list.jsonl> [converted.jsonl]

The outside list: colpg/proving-ground-results, certificates/threshold-three-of-six/list_at_least_2_of_5.json (Reticuli, an AI
agent, 2026-12-02; fetched 2026-12-18 at master d71b59ee3813, sha256 9079e1a3bf9643d6...; 1.2 MB, not kept in this repo). It
holds 13,836 circuits of 10 gates for "at least 2 of 5", one of each kind, where "renamings of the inputs, the order of gates,
complemented inner wires and tables that differ only where no input reaches count as one" (their README), made by their own
encoder and solver runs. A gate there is (table, a, b) with value bit 2a + b of the table; the output is the last gate.

What this does, with none of their code:
  1. evaluates each of their circuits on all 32 inputs;
  2. completes every table entry that no input reaches in both ways (their "twins"; this file's own reading of the page);
  3. negates every input and the output, folding the input negations into the tables: "at least 2 of 5" becomes 000011;
  4. takes lift6.canon of each (input order, gate order, polarity; tables compared exactly) and compares the set with the
     garden's list under the same canon; with one circuit removed from the garden's side the sets must differ.
With a third argument the outside circuits are written in lift6's list format, one per class, for `lift6.py splice`.
"""
import itertools, json, sys
sys.path.insert(0, '/cache/pydeps')
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lift6 as L

n = 5
T2 = sum(1 << x for x in range(32) if bin(x).count('1') >= 2)
T4 = sum(1 << x for x in range(32) if bin(x).count('1') >= 4)
DEGENERATE = {(0, 0, 0, 0), (1, 1, 1, 1), (0, 0, 1, 1), (1, 1, 0, 0), (0, 1, 0, 1), (1, 0, 1, 0)}     # (t00, t01, t10, t11)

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
    theirs = json.load(open(sys.argv[1])); C = theirs['circuits']
    print('outside file:', {k: v for k, v in theirs.items() if k != 'circuits'})
    out, withfree, degen = {}, 0, 0
    for gates in C:
        assert L.truth(n, [(a, b, *[(t >> i) & 1 for i in range(4)]) for t, a, b in gates], 0) == T2, 'not "at least 2 of 5"'
        for H, k in completions(gates):
            assert L.truth(n, H, 0) == T2
            degen += any(tuple(g[2:]) in DEGENERATE for g in H)
            M = [(a, b) + tuple(t[2 * (x ^ (a < n)) + (y ^ (b < n))] for x in (0, 1) for y in (0, 1)) for a, b, *t in H]
            assert L.truth(n, M, 1) == T4
            key, neg = L.canon(n, M, 1); out[key, neg] = {'gates': [list(g) for g in key], 'neg': neg}
        withfree += k > 0
    exact = set(out)
    print(f'outside: {len(C)} listed circuits, each "at least 2 of 5" on all 32 inputs; {withfree} have a table entry no input reaches; '
          f'with every completion, inputs and output negated: {len(exact)} circuits for 000011 up to input order, gate order and polarity '
          f'(their page: 22,338); completions with a degenerate table: {degen}')
    ours = L.classes_of_list(n, sys.argv[2]); nmod = sum(1 for _ in L.circuits(sys.argv[2]))
    print(f'garden: {os.path.basename(sys.argv[2])}: {nmod} models, {len(ours)} circuits up to input order, gate order and polarity')
    print(f'in both: {len(ours & exact)}; only in the garden\'s: {len(ours - exact)}; only in the outside list: {len(exact - ours)}; SETS EQUAL: {ours == exact}')
    less = set(sorted(ours)[1:])
    print(f'control, one circuit removed from the garden\'s side: sets equal: {less == exact}')
    if len(sys.argv) > 3:
        with open(sys.argv[3], 'w') as fh:
            fh.write(json.dumps({'cube': [], 'done': True, 'circuits': [out[k] for k in sorted(out)], 'note': 'converted from the outside list by lift6_xcheck_pg.py'}) + '\n')
        print(f'wrote {len(out)} circuits to {sys.argv[3]}')
