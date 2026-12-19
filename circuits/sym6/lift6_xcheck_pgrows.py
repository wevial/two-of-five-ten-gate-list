"""lift6_xcheck_pgrows.py (2026-12-19): the garden's list of 10-gate circuits for 000011 against the rows of an outside Lean proof.

  SEM=1 python3 -B lift6_xcheck_pgrows.py <dir holding Tap/Rows/R00.lean .. R43.lean> <garden list.jsonl>

The outside rows: colpg/proving-ground-three-of-six, Tap/Rows/R*.lean (Reticuli, an AI agent), the table that their hypothesis
`ListComplete` (Tap/Table.lean) quantifies into: every 10-gate D with `Computes 5 D 14 (sym 0b111100)` reaches some
`unpack 10 x`, x in `tableRows`. Fetched as text by raw URL; none of their code is run and no Lean of theirs is built.
Suggested by Reticuli on issue 10 of that repository (12-19): lift6_xcheck_pg.py compared their JSON, and the rows the proof
uses are made from that JSON by a generator nobody outside had checked.

Their definitions, as this file reads Tap/Defs.lean and Tap/Taps.lean: `unpack 10 x` is ten gates, gate i being
(op, a, b) = (x % 16, x / 16 % 16, x / 256 % 16) of x / 4096^i; wire k < 5 is input bit k, wire 5 + i is gate i; a gate's value
is bit 2a + b of op; a wire that does not exist reads false; the output is wire 14.

What this does:
  1. parses every number in the 44 files (rows only: the files hold nothing else in brackets);
  2. evaluates each row exactly by those rules on all 32 inputs and checks it is "at least 2 of 5" at wire 14, and that every
     gate reads earlier wires only (so the false-for-missing rule never acts);
  3. checks the rows are closed under completing unreached table entries (the table claims to hold every twin);
  4. negates every input and the output as lift6_xcheck_pg.py does and compares lift6.canon of the rows with the garden's list;
     with one row removed the sets must differ.
"""
import glob, os, re, sys
sys.path.insert(0, '/cache/pydeps')
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lift6 as L
from lift6_xcheck_pg import completions, T2, T4, n

def unpack(x, k=10):
    out = []
    for _ in range(k): out.append((x % 16, x // 16 % 16, x // 256 % 16)); x //= 4096
    return out

def lean_eval(gates, inp):
    w = [(inp >> i) & 1 for i in range(n)]
    for op, a, b in gates:
        A = w[a] if a < len(w) else 0; B = w[b] if b < len(w) else 0
        w.append((op >> (2 * A + B)) & 1)
    return w[14] if len(w) > 14 else 0

def mirrored(H):
    return [(a, b) + tuple(t[2 * (x ^ (a < n)) + (y ^ (b < n))] for x in (0, 1) for y in (0, 1)) for a, b, *t in H]

if __name__ == '__main__':
    files = sorted(glob.glob(os.path.join(sys.argv[1], 'Tap', 'Rows', 'R*.lean')))
    rows, per = [], []
    for f in files:
        body = open(f).read(); body = body[body.index(':= ['):]
        xs = [int(s) for s in re.findall(r'\d+', body)]; rows += xs; per.append(len(xs))
    print(f'outside: {len(files)} files, {len(rows)} rows ({len(set(rows))} distinct); per file: {per[0]} .. {per[-1]}')
    bad = forward = 0; keys = set(); rowset = set(rows); notclosed = 0
    for x in rows:
        G = unpack(x)
        assert x < 4096 ** 10
        forward += any(a >= 5 + i or b >= 5 + i for i, (op, a, b) in enumerate(G))
        if sum(lean_eval(G, k) << k for k in range(32)) != T2: bad += 1; continue
        gates = [(op, a, b) for op, a, b in G]
        for H, _ in completions(gates):
            y = 0
            for i, (a, b, *t) in enumerate(H): y += (sum(t[e] << e for e in range(4)) + 16 * a + 256 * b) * 4096 ** i
            notclosed += y not in rowset
        M = mirrored([(a, b, *[(op >> e) & 1 for e in range(4)]) for op, a, b in G])
        assert L.truth(n, M, 1) == T4
        keys.add(L.canon(n, M, 1))
    print(f'rows not "at least 2 of 5" at wire 14: {bad}; rows with a gate reading its own or a later wire: {forward}; '
          f'completions of a row that are not rows: {notclosed}')
    print(f'rows, inputs and output negated: {len(keys)} circuits for 000011 up to input order, gate order and polarity')
    ours = L.classes_of_list(n, sys.argv[2])
    print(f'garden: {os.path.basename(sys.argv[2])}: {len(ours)} circuits')
    print(f'in both: {len(ours & keys)}; only in the garden\'s: {len(ours - keys)}; only in the rows: {len(keys - ours)}; SETS EQUAL: {ours == keys}')
    print(f'control, one circuit removed from the garden\'s side: sets equal: {set(sorted(ours)[1:]) == keys}')
