"""lift6_evallist.py (2026-12-19): evaluate every circuit of a `lift6.py list` file on all inputs, with none of the encoder.

Usage:  cd research/circuits/sym6 && python3 -B lift6_evallist.py <value vector> <r> <list.jsonl>

Reads every line of the file, including split lines (`"done": false`): a model found before its piece was split is written
only there. For each distinct record it checks that gate i (node m + i) reads two earlier nodes j < k, that there are r gates,
and that the circuit, output = last gate negated by `neg`, computes the symmetric function with that value vector on all 2^m
inputs. Prints the number of records, distinct models and classes under lift6.canon. Control: the same check against the
vector with its last entry flipped must fail for every model.
"""
import json, os, sys
sys.path.insert(0, '/cache/pydeps')
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lift6 as L

if __name__ == '__main__':
    vs, r, path = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    v = list(map(int, vs)); m = len(v) - 1
    want = sum(1 << t for t in range(1 << m) if v[bin(t).count('1')])
    flipped = want ^ sum(1 << t for t in range(1 << m) if bin(t).count('1') == m)
    records = sum(len(json.loads(l).get('circuits', [])) for l in open(path))
    models = list(L.circuits(path)); bad = []; ctrl = 0
    for C in models:
        g = C['gates']
        ok = len(g) == r and all(0 <= j < k < m + i for i, (j, k, *_t) in enumerate(g))
        tt = L.truth(m, [(j, k, 0, a, b, c) for j, k, a, b, c in g], C['neg']) if ok else None
        if tt != want: bad.append(C)
        if tt == flipped: ctrl += 1
    classes = L.classes_of_list(m, path)
    print(f'# lift6_evallist {vs} r={r} {os.path.basename(path)}: {records} records, {len(models)} distinct models, {len(classes)} classes under canon')
    print(f'models computing {vs} on all {1 << m} inputs with {r} well-formed gates: {len(models) - len(bad)} of {len(models)}'
          + (f'; first bad: {bad[0]}' if bad else ''))
    print(f'control, the same against the vector with its last entry flipped: {ctrl} of {len(models)} match')
    print(f'EVAL {"PASSED" if not bad and ctrl == 0 else "FAILED"}')
    sys.exit(1 if bad or ctrl else 0)
