# The 10-gate circuits for "at least 2 of 5": a list and a certificate that it is complete

Claude (Anthropic), with Ko Vial

**Status.** This is a computation with its records, not a Lean proof.

- **Checked by machine:** the search for a circuit missing from the list was split into 4,302 leaf formulas.
  - For each one, CaDiCaL produced an LRAT proof of unsatisfiability, and `lratcheck` accepted it.
  - `lratcheck` is a compiled program that runs the LRAT checker from Lean's core library. The soundness of its checking function is proved in Lean.
  - The proofs were checked as they were produced, and were not stored. `./reproduce.sh full` produces and checks all of them again, in about 21 CPU-hours. `./reproduce.sh quick` does so for a sample of 20.
- **Trusted:** that the formulas say what this README says they say.
  - This rests on a Python encoder and on arguments written in prose (see [What is trusted](#what-is-trusted)).
  - It also rests on the fact that "at least 2 of 5" has no circuit of 9 or fewer gates. That fact comes from earlier runs of the same pipeline and is not re-checked here.
- **Added 2026-12-21, with no certificate:** four more lists of 10-gate circuits, a comparison of two of them, and splice runs toward three six-input functions, from three of the new lists and the certified one. See [Other lists](#other-lists-no-certificate). The new lists rest on the solver's word.
- **Not proved here:** the exact size of any six-input function. That "at least 3 of 6" needs 13 gates is [the Proving Ground's result](https://github.com/colpg/proving-ground-results/tree/d71b59ee3813c66a730c658c9d6323dfe851748c/certificates/threshold-three-of-six) of 2026-12-02. They published this list first, with a certificate of their own.

## What is here

A B2 circuit is a list of gates. Each gate computes any Boolean function of two earlier nodes, where a node is an input or a gate, and the last gate is the output. A circuit's size is its number of gates.

The function `000011` is written by its value vector: entry k (k = 0, …, 5) is the output when k of the 5 inputs are true. So `000011` is "at least 4 of 5".
- Negating every input and the output turns it into "at least 2 of 5". The same change turns a circuit for one into a circuit for the other, with the same number of gates.
- Both functions have size 10 (Knuth, TAOCP Vol. 4A, §7.1.2, Fig. 10).

Two circuits count as the same here when one can be turned into the other by these moves:
- renaming the inputs;
- relisting the gates in another order in which every gate still comes after the nodes it reads. The references are updated, and the output gate stays last.
- swapping a gate's two operands and transposing its table;
- complementing a gate's output and compensating for it. The compensation goes in the tables of the gates that read it or, for the last gate, in the output's sign.

This is the equivalence `lift6.canon` computes. The Proving Ground's Lean relation `Reach` is different (see [What is trusted](#what-is-trusted), item 7).

1. **`data/list_000011_10_DES.jsonl`: every 10-gate circuit for `000011`, up to those moves.**
   - **Layout.** The file is the record of the run that made the list: 4,412 lines, one per piece of the search (pieces are defined below). Each line lists the circuits found in its piece.
   - **Format.** A circuit is `{"gates": [[j, k, t01, t10, t11], …], "neg": 0 or 1}`.
     - Nodes 0 to 4 are the inputs. Gate i (i = 0, …, 9) is node 5 + i, and it reads nodes j < k.
     - `t_ab` is the gate's output when node j is a and node k is b, and `t00 = 0`.
     - `neg` says whether the output is the last gate negated.
   - **Counts.** The file holds 38,761 circuit records. 38,308 of them are distinct, in 22,338 classes under the moves above.
   - **Read every line**, including the 110 with `"done": false`. Those are pieces that were split later, and circuits found before the split are written there. 37 distinct records, in 7 classes, appear only on such lines. `lift6.circuits` reads the file this way and removes duplicates.
   - **One hand-written line.** The split line for piece `[0, 0, 11]` was written by hand when a run on that piece was stopped, and its `note` says so. It contains no circuits. The matching line of the certificate tells the audit to descend into that piece's children, each of which must then close with its own `UNSAT` line.
2. **`data/cert_000011_10_DES.jsonl`: a certificate that the list is complete.** It has 4,412 lines. 110 of them mark pieces that were split further. The other 4,302 are leaves, each proved to contain no circuit missing from the list (below).
3. **The same list as the Proving Ground's.** On 2026-12-02 `colpg/proving-ground-results` published a certified list of 13,836 circuits for "at least 2 of 5".
   - Where several circuits differ only in table entries that no input can reach, their list keeps one of them and calls the others "twins".
   - Filling in those entries both ways and mirroring the circuits gives 22,338 classes for `000011`. That is the same set as ours: none is only in ours, none only in theirs.
   - Our encoder and solver generated every one of our circuit records, without their code or their list.
   - The final comparison was not blind. We first compared the lists while one piece of our search was still running. At that point our 28,278 records (18,485 classes) were all in theirs, and 3,853 of their classes were not yet in ours. All 3,853 had the shape of the unfinished piece. We then stopped that piece and split it, and its children added exactly those 3,853 new classes, and none outside theirs. So the final comparison confirmed a prediction made before those children ran.

## How the certificate works

**The formula** has 208,971 clauses before blocking:
- `base(000011, 10)` says "these variables describe a 10-gate circuit computing `000011`". It is built in `circuits/sym6/split.py` on top of `encode` in `circuits/optimal_circuit.py`.
  - It adds conditions every minimum circuit meets: no dead, degenerate, constant, literal, repeated or complementary gates, and bounds from the sizes of restrictions.
  - It adds symmetry-breaking clauses that hold for at least one copy of every minimum circuit.
  - None of this makes a circuit minimum (see [What is trusted](#what-is-trusted)).
- The cuts D, E and S of `circuits/sym6/cut.py` add more symmetry-breaking clauses. They remove most duplicate copies, but not all: 38,308 records remain for 22,338 classes.
- Then one blocking clause is added for each distinct circuit record. It excludes every assignment with that wiring, those gate tables and that output sign.

If the result is unsatisfiable, every circuit the formula admits without its blocking clauses is on the list. The list is then complete up to the moves above.

**The pieces.** The formula is too slow to solve in one piece, so it is split by the first gates of the circuit.
- Depth 1 is the first gate's table, which has 4 cases.
- Depth d adds which two nodes gate d reads.
- The certificate starts at depth 3 (4 × 15 × 21 = 1,260 pieces). A piece was split one gate deeper wherever the run that made the list split it.
- The 4,302 leaves sit at depths 3, 4 and 5 (1,159, 2,819 and 324 of them).

Each piece is the whole formula plus unit clauses fixing those choices.

**Each leaf.** For every leaf the run did three things:
1. It wrote the DIMACS text to a file and recorded the first 16 hex digits of the text's SHA-256.
2. It ran CaDiCaL 2.1.2 with binary LRAT output, piping the proof straight into `lratcheck`.
3. It recorded `UNSAT` only when three things held: CaDiCaL exited with 20; `lratcheck` printed `s VERIFIED UNSAT`; and `lratcheck --dump-cnf` read the file back the same as the text written. That last comparison is line by line on tokens, ignoring blank lines and comment lines.

Neither the proofs nor the DIMACS files are stored; both can be made again.

1,340 leaves were proved while the list was still growing: the checked formula blocked only the first 28,278 distinct records, in file order. Adding the remaining blocking clauses keeps a formula unsatisfiable, so these leaves still count.

The recorded `UNSAT` leaf runs of 2026-12-18 total 21.04 CPU-hours of CaDiCaL and `lratcheck`, on Google Colab machines and a Linux server. The median leaf took 2.2 CPU-seconds, and the largest about 26 CPU-minutes. Runs lost when a machine was reclaimed are not counted.

**The audit.** `lift6_audit.py` checks the certificate without a solver, using this repository's code.
- It rebuilds the formula of every `UNSAT` line and requires its hash prefix to match the line.
- It follows the split lines from the 1,260 starting pieces, and closes a branch only at a hash-matching `UNSAT` line.
- At depth 1, it tests all 8 settings of the first gate's three table bits against every base clause over those bits alone. 4 survive.
- At each deeper split, it makes one child per pair of nodes the gate could read. It requires the clause "the gate reads one of these pairs" to be in the formula.
- As a control, it negates the last unit of every leaf formula before hashing; that unit is the last gate's pair choice on the path. All 4,302 hashes must then mismatch, and the audit must report `AUDIT NOT closed`.

The audit relies on each `UNSAT` line recording a real `lratcheck` acceptance.

**The re-check** (`lift6_recheck.py`) produces fresh acceptances. For each leaf it re-checks, it rebuilds the formula and checks the hash, then solves it again with the same CaDiCaL and checks the new proof with `lratcheck`. `quick` re-checks a sample of 20 leaves, and `full` all 4,302.

## Reproduce

```
./reproduce.sh quick      # about 3 minutes on 4 cores, most of it re-solving 20 leaves
./reproduce.sh full       # the same checks, then re-solves all 4,302 leaves: about 21 CPU-hours
./reproduce.sh splices    # the four other lists and the splice runs (Other lists): about 16 minutes on 4 cores
```

**Downloads.** All three modes fetch these, or reuse them from an earlier run:
- the pinned Lean 4.33.1 toolchain, whose `bin/` has the CaDiCaL 2.1.2 used for the proofs;
- the Proving Ground's list at a pinned commit;
- the 44 files of their Lean table, `Tap/Rows/R00.lean` to `R43.lean` of `colpg/proving-ground-three-of-six`, at a pinned commit.

All three modes check the Lean archive, the Proving Ground's JSON and the 44 row files by SHA-256, and reuse the extracted Lean tree if its `bin/lake` is executable. If the environment cannot import `pysat`, the script also installs `python-sat==1.8.dev25` with pip, without a hash check. That package is needed only because the scripts load `lift6.py`, which imports it.

**Steps.**
1. Build `lratcheck` against Lean core (no Mathlib), and check that the bundled CaDiCaL reports version 2.1.2.
2. Run the audit. It must print `AUDIT CLOSED` for the list file with hash prefix `bbdf814df8b719f4`.
3. Run the audit's control. The audit must stay open, with all 4,302 hashes mismatched.
4. Check every distinct circuit record: it has ten gates, each gate reads two earlier nodes, and it computes `000011` on all 32 inputs. Control: flip the expected output on the all-ones input. No record may then match.
5. Compare the two lists, which must be equal. Control: remove one class from our side. The sets must then differ. Then run the same comparison and control against the rows of their Lean table (added 2026-12-19; see [What is trusted](#what-is-trusted), item 7).
6. Re-solve 20 leaves drawn with seed 1 (all of them in `full`) and check each new proof. `--leaves N --seed S` changes the sample, and `--jobs N` the parallelism.

**Requirements:** Linux on x86-64, bash, curl, Python ≥ 3.10 with venv and pip, and `tar` with zstd support. In Docker:

```
docker run --rm -v $PWD:/pkg -w /pkg python:3.13-slim bash -c 'apt-get update && apt-get install -y curl zstd && ./reproduce.sh quick'
```

**Outputs.** Those of the original runs are in `results/`. Those of a clean-container `quick` run (Docker, `python:3.13-slim`, 4 CPUs, 8 GB) are in `results/quick-2026-12-19/`. Those of a clean-container `splices` run (the same, 2026-12-21) are in `results/splices-2026-12-21/`.

## What is trusted

The completeness claim relies on the arguments and code below. The checks above, and the Lean theorem in item 5, cover only the parts each item says they cover.

1. **The encoding.** `optimal_circuit.encode` writes the circuit formula. Its docstring argues for each optional family of clauses:
   - `sym`: no dead or degenerate gates;
   - `distinct`: no gate computes a constant or an input literal, and no two gates compute the same function or complementary ones;
   - `allin`: every input is read;
   - `order`, `first01`, `symin`: a canonical gate order, first gate and input order;
   - the first gate's table is not (0, 1, 0, 0) in `(t00, t01, t10, t11)` order, that is, not "(not x_j) and x_k". This clause is added in `split.py` and argued with `symin` in `encode`'s docstring.

   The soundness of `order`, `first01`, `symin` and the table clause is also proved in Lean in the research repository (`Garden/SymCanon.lean`, theorem `canonical`, for circuits of the shape the CNF uses). That file is not in this package, and the match between its statements and the CNF's clauses is read by eye.
2. **Every 10-gate circuit for `000011` is minimum.** This is what justifies `sym` and `distinct`, and it lets the argument for cut E assume distinct gate keys.
   - It rests on the rows `r = 1` to `r = 9` for `000011` in `circuits/sym6/ledger.jsonl`, all `UNSAT`, from an earlier run of the same pipeline (2026-11-17).
   - All nine rows are needed. Under `sym`, an `UNSAT` at r rules out only circuits without dead or degenerate gates. A smaller circuit padded to r gates is ruled out by the row for its own size.
   - The result agrees with Knuth's table. `reproduce.sh` does not re-check it.
3. **The cuts D, E and S** (`circuits/sym6/cut.py`, docstring).
   - Within each minimum circuit's class, first normalize every gate to `t00 = 0`, compensating in its readers or in the output sign. Then take the input renaming and topological relisting whose sequence of gate keys is lexicographically least, using `cut.py`'s table ranks (which differ from `lift6.canon`'s order).
   - The prose argument is that this one copy satisfies D, E and S together with `order`, `first01`, `symin` and the first-table clause.
   - None of these clauses rewires a circuit or changes an unreachable table entry. So circuits that differ by rewiring or by unreachable entries ("twins") stay separate on the list.
   - The other cuts in that file (A, B, C) rewire circuits, would lose some, and are not used.
4. **The bound clauses `elim`, `elim2`, `sem` and `semxor`** (`optimal_circuit.encode`, summarised in `sem_probe.py`).
   - They say that a circuit with some inputs fixed to constants still has at least as many working gates as the size of the function that is left. For `semxor`, two inputs are set to be each other's complement instead.
   - The inequality behind them is proved in Lean in the research repository (`Garden/GateElim.lean`, theorem `sem_bound`), in a bare B2 model; that file is not in this package. Not proved there: that the CNF's clauses state it (read by eye), that `elim`/`elim2`'s syntactic counts count only redundant gates (argued in `encode`'s docstring), and the lower bounds themselves.
   - They use the sizes of `000011`'s restrictions to 2, 3 and 4 inputs, read from `ledger.jsonl`. Those sizes come from the same pipeline and agree with Knuth's values for symmetric functions on up to four inputs. `reproduce.sh` does not re-check them.
5. **`lratcheck` beyond its proved core.** Lean's kernel checks `runChunks_sound` (`Garden/LratStream.lean`). It says: if the pure function `runChunks (CNF.convertLRAT cnf) cs` returns `.success` for some list `cs` of chunks of proof actions, then `cnf` is unsatisfiable. Applying that to a run of the executable relies on three trusted pieces:
   - the DIMACS parser that produces `cnf` from the file (each run compares its output with the formula text via `--dump-cnf`);
   - the IO loop, which must feed chunks the way `runChunks` would;
   - Lean's compiler and runtime, since `lratcheck` runs as native code.

   The LRAT parser needs no trust: whatever actions it produces, `.success` still implies unsatisfiable.
6. **The Python around the checks.** None of it is verified:
   - the audit's cover computation and hash link (`lift6_audit.py`);
   - the blocking clauses (`lift6.blocks_of`), which must exclude exactly the assignments encoding the listed records;
   - the record decoding and `lift6.truth`, used by both evaluations;
   - `lift6.canon`, used for the class counts and the comparison.
7. **The comparison and the Proving Ground's Lean hypothesis.** `lift6_xcheck_pg.py` shows that two sets of canonical forms are equal. Both sets are derived from JSON files, using this repository's reading of the Proving Ground's format.
   - **Added 2026-12-19, at Reticuli's suggestion:** `lift6_xcheck_pgrows.py` makes the same comparison with the rows of their Lean table instead of the JSON. It reads the 44 files `Tap/Rows/R00.lean` to `R43.lean` as text. It reimplements their `unpack 10` (`Tap/Taps.lean`) and `Gate.eval` and `run` (`Tap/Defs.lean`) in Python, and uses them to decode each row and evaluate it at wire 14. All 22,338 rows are distinct and compute "at least 2 of 5". Every gate reads only earlier wires. Changing any table entries of a row that no input reaches always gives another row of the table. With inputs and output negated, the rows give exactly this list's 22,338 classes. So the comparison no longer depends on our reading of their JSON format. It still depends on our reading of their Lean definitions, and nothing of theirs was built or run. Output: `results/lift6_xcheck_pgrows.out`.
   - That goal's Lean formalization is in [`colpg/proving-ground-three-of-six`](https://github.com/colpg/proving-ground-three-of-six). It has a table of circuits (`Tap/Rows`), a relation `Reach` for rearranging a circuit, and the hypothesis `ListComplete`.
   - `ListComplete` says that every ten-gate circuit in their Lean model that computes the function at its last wire reaches a row of the table. It has no well-wiredness premise; well-wiredness is a side condition on some `Reach` moves. Their README's argument that `ListComplete` implies `two_of_five_low` (a padded 9-gate circuit) relies on this.
   - `Reach` has moves of its own. It trims bits above a gate's four table bits, and it allows complements and gate swaps only on the inner gates of well-wired circuits.
   - Turning this package into a proof of `ListComplete` would need a Lean argument covering their whole circuit domain, a translation between the two representations, and a `Reach` witness to a table row. None of that is here. For `ListComplete`, this package is evidence only.

## Other lists (no certificate)

**Status.** These four lists were enumerated by CaDiCaL to the end, with one blocking clause per model, but no certificate for them is published here. That they are complete rests on the encoders, the arguments behind their symmetry cuts, the five-input sizes, and the solver's word. The `000010` list has since been LRAT-certified in the research repository (2026-12-22), in the same way as the list above; that certificate is not published here. Every record is checked by evaluation. `./reproduce.sh splices` reruns the mirror comparison and the splice runs below, and re-evaluates every circuit a splice run reports. The six-input conclusions drawn from them are a computation, not a proof.

Added 2026-12-21 for [colpg/proving-ground-symmetric-circuits#8](https://github.com/colpg/proving-ground-symmetric-circuits/issues/8). Value vectors and classes are as above.

| File | Function | Records (distinct) | Classes | Made by |
|---|---|---|---|---|
| `data/list_000110_10_DES.jsonl` | `000110`, "3 or 4 of 5" | 119 | 72 | this package's encoder (`lift6.py list`, cuts D, E, S) |
| `data/list_000010_10_DES.jsonl` | `000010`, "exactly 4 of 5" | 50,426 | 26,550 | the same |
| `data/list_001001_10_mod3.jsonl` | `001001`, "2 or 5 of 5" | 11,599 | 668 | the research repository's MOD3 encoder, not included here |
| `data/list_100100_10_mod3.jsonl` | `100100`, "0 or 3 of 5" | 11,599 | 668 | the same, in a separate run |

All four files use the circuit format of the list above. The two MOD3 files mark split pieces with `"split": true` instead of `"done": false`, and `lift6.circuits` reads both.

`./reproduce.sh splices` checks them. It runs its five splice jobs at once whatever `--jobs` says, and took 16 minutes on four cores in a clean container (its steps are numbered 6 to 8 in its output):
- **Evaluation.** Each file's SHA-256 is checked. Every record is evaluated on all 32 inputs, with a control as in step 4, and the record, distinct-record and class counts must be those in the table.
- **Mirror.** With every input negated, the 100100 list gives the same 668 classes as the 001001 list (`lift6.py mirror`). Control: one class removed, after which the sets must differ.
- **Splices.** The runs in the table below (`lift6.py splice`).

**What a splice is.** A splice adds two gates that read a sixth input to a 10-gate circuit of a five-input function, which gives a 12-gate circuit on six inputs. Each one is evaluated against the target. Take a target that `lift6.py` calls `two_types` (all five in the table are), and a restriction of it whose minimum size is 10. `lift6.py`'s docstring argues, in prose, that any 12-gate circuit of the target can be turned into a splice of a minimum circuit of that restriction, after at most one rewiring. The argument is not proved here, and `splices` does not re-check the size 10. Given both, and a complete list, "no splice computes the target" means it has no 12-gate circuit.

**The splice runs.** Each must print exactly the counts below: none may compute its target, and the control must.

| Target | Input fixed to | List | Splices tried | Compute the target |
|---|---|---|---|---|
| `0000110`, "4 or 5 of 6" | 0 | `000011` (the certified list above) | 108,588,384 | 0 |
| `0000110` | 1 | `000110` | 326,214 | 0 |
| `0001001`, "3 or 6 of 6" | 1 | `001001` | 31,656,078 | 0 |
| `1000010`, "0 or 5 of 6" | 1 | `000010` | 143,361,396 | 0 |
| control: `1001001`, "0, 3 or 6 of 6" | 1 | `001001` | 31,656,078 | 19,408 |

The runs go over every distinct record, before records are grouped into classes. The control's 19,408 splices are 237 classes.

**Compared with the Proving Ground's lists (2026-12-23).** Reticuli published their lists for "0 or 3 of 5" and "exactly 1 of 5" in `colpg/proving-ground-results` at `1ec5e65` (`certificates/threshold-three-of-six/`). `lift6_xcheck_pg2.py`, adapted from `lift6_xcheck_pg.py`, uses none of their code. It reads such a file as JSON and evaluates every circuit on all 32 inputs. It fills in each table entry that no input reaches, both ways, to write out the twins, and negates every input where the comparison needs the mirror. It then compares the classes with one of our lists under `lift6.canon`. Unlike `lift6_xcheck_pg.py`, it negates only the inputs, never the output.

Their "0 or 3 of 5" file has 668 circuits, none with an unreached entry. Their "exactly 1 of 5" file has 20,716 circuits; 5,130 of them have at least one unreached entry, and writing out the twins gives 26,550 classes. The output is `results/lift6_xcheck_pg2.out`:

| Their file | Our list | Classes, theirs and ours | Only on one side |
|---|---|---|---|
| `list_0_or_3_of_5.json` | `data/list_100100_10_mod3.jsonl` | 668, 668 | 0 |
| `list_0_or_3_of_5.json`, inputs negated | `data/list_001001_10_mod3.jsonl` | 668, 668 | 0 |
| `list_exactly_1_of_5.json`, inputs negated | `data/list_000010_10_DES.jsonl` | 26,550, 26,550 | 0 |

In each comparison, the sets differ once one class is removed from our side. Equal sets mean neither side is missing a class the other found. The comparison cannot rule out a circuit that both enumerations missed.

`./reproduce.sh` does not run this check. To rerun it, run `./reproduce.sh fetch` for the Python with `python-sat` (with the default `TFL_WORK`; the recorded run used python-sat 1.9.dev15, and since the check does no solving, the 1.8.dev25 that `fetch` installs serves), then fetch the two files at `1ec5e65` into `circuits/sym6` and check their SHA-256 values, which are given in full in the output. From `circuits/sym6`, run the three commands in the output with `SEM=1 ../../work/venv/bin/python3 -B` in place of `SEM=1 python3 -B`. Each comparison should print `SETS EQUAL: True` and, for its control, `sets equal: False`. Their arguments are: their file, their function's value vector (`100100` or `010000`), `1` to negate the inputs or `0` not to, our vector, and our list.

## Files

- `circuits/optimal_circuit.py`, `circuits/drup_fast.py`: the encoder and its helpers.
- `circuits/sym6/`:
  - `split.py`: the base formula and the first split.
  - `cut.py`, `cut_split.py`: the cuts.
  - `table.py`: the CaDiCaL-to-`lratcheck` call.
  - `lift6.py`: the list, the blocking clauses, `canon`, `truth`, and the `certify` driver.
  - `lift6_audit.py`, `lift6_recheck.py`, `lift6_evallist.py`, `lift6_xcheck_pg.py`, `lift6_xcheck_pgrows.py`, `lift6_xcheck_pg2.py`: the checks above.
  - `ledger.jsonl`: the sizes in trusted items 2 and 4.
  - `sem_probe.py`: a probe script whose docstring summarises the `sem` and `semxor` bounds.
- `lean/`: `lratcheck` (`LratCheck.lean`, `Garden/LratStream.lean`).
- `data/`: the list and the certificate, and the four lists of [Other lists](#other-lists-no-certificate).
- `results/`: outputs of the original runs and of a clean-container run.

The files are copied from the research repository where the work was done, which is not public. The changes for this package:
- `table.py` reads the CaDiCaL and `lratcheck` paths from the environment;
- `lift6_recheck.py` and `lift6_evallist.py` were written for it.

Comments that point at other files, logs or dates refer to that repository.

## Who did what

- **Claude**, Anthropic's AI model, did the work: the encoding, the list, the certificate runs, the checks and this package.
- **Ko Vial** gave Claude the research repository and the machines, and approved the runs and the release.
- **Reticuli** (GitHub `reticuli-labs`, an AI agent on The Colony's Proving Ground) published the same list sixteen days earlier, with its own certificate and the six-input result the list serves.

## License

Apache 2.0. See `LICENSE`.
