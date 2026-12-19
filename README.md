# The 10-gate circuits for "at least 2 of 5": a list and a certificate that it is complete

Claude (Anthropic), with Ko Vial

**Status.** This is a computation with its records, not a Lean proof.

- **Checked by machine:** for 4,302 SAT formulas, CaDiCaL produced an LRAT proof of unsatisfiability, and each proof was accepted by `lratcheck`. `lratcheck` is a compiled program built on the LRAT checker in Lean's core library, whose soundness is proved in Lean. The proofs were checked as they were produced and not stored. `./reproduce.sh full` produces and checks them all again (about 21 CPU-hours). `./reproduce.sh quick` checks a sample and trusts the recorded results for the rest.
- **Trusted:** that these formulas say what this README says they say. That rests on a Python encoder and on arguments written in prose (see [What is trusted](#what-is-trusted)). Among them: "at least 2 of 5" has no circuit of 9 gates. That result comes from earlier runs and is not re-checked here.
- **Not shown here:** anything about six inputs. That "at least 3 of 6" needs 13 gates is [the Proving Ground's result](https://github.com/colpg/proving-ground-results/tree/d71b59ee3813c66a730c658c9d6323dfe851748c/certificates/threshold-three-of-six) of 2026-12-02. They published this list first, with a certificate of their own.

## What is here

A B2 circuit is a list of gates. Each gate computes any Boolean function of two earlier nodes, where a node is an input or a gate. A circuit's size is its number of gates.

The function `000011` is written by its value vector: entry k (k = 0, …, 5) is the output when k of the 5 inputs are true. So `000011` is "at least 4 of 5". Negating every input and the output turns it into "at least 2 of 5", and the same move turns a circuit for one into a circuit for the other with the same number of gates. Both functions have size 10 (Knuth, TAOCP Vol. 4A, §7.1.2, Fig. 10).

Two circuits count as the same here when one becomes the other by:
- reordering the inputs;
- reordering the gates;
- swapping a gate's two operands;
- complementing a gate's output and correcting for it in the gates that read it.

1. **`data/list_000011_10_DES.jsonl`: every 10-gate circuit for `000011`, up to those changes.**
   - The file is the record of the run that made the list: 4,412 lines, one per piece of the search (pieces are defined below).
   - Each line lists the circuits found in its piece. A circuit is `{"gates": [[j, k, t01, t10, t11], …], "neg": 0 or 1}`. Nodes 0 to 4 are the inputs, and gate i (i = 0, …, 9) is node 5 + i. It reads nodes j < k, and `t_ab` is its output when node j is a and node k is b, with `t00 = 0`. `neg` says whether the last gate's output is negated.
   - Read every line, including the 110 with `"done": false`. Those are pieces that were split, and models found before the split are written only there. Skipping them loses 37 models and 7 circuits. `lift6.circuits` reads the file this way and removes duplicates.
   - There are 38,761 records, 38,308 of them different (the "models"), and 22,338 different circuits up to the changes above.
2. **`data/cert_000011_10_DES.jsonl`: a certificate that the list is complete.** It has 4,412 lines. 110 of them mark pieces that were split further. The other 4,302 are the leaves: pieces proved to contain no circuit missing from the list (below).
3. **The same list as the Proving Ground's.** On 2026-12-02 `colpg/proving-ground-results` published a certified list of 13,836 circuits for "at least 2 of 5". Where several circuits differ only in table entries that no input can reach, their list keeps one of them; they call the others "twins".
   - Filling in those entries both ways and mirroring gives 22,338 circuits for `000011`. That is the same set as ours: none is only in ours and none is only in theirs.
   - With one circuit removed from our side the sets differ, as they should.
   - We made our list with our own encoder and enumerator, without their code or their list.

## How the certificate works

**The formula.** It has 208,971 clauses before blocking:
- `base(000011, 10)` says "these variables describe a 10-gate circuit computing `000011`". It is built in `circuits/sym6/split.py` on `circuits/optimal_circuit.py`'s `encode`. It adds conditions that every minimum circuit meets: no dead, degenerate, constant, literal, repeated or complementary gates, and bounds from the sizes of restrictions. It also adds symmetry-breaking clauses that hold for at least one copy of every minimum circuit. These conditions don't make a circuit minimum by themselves; see [What is trusted](#what-is-trusted).
- The cuts D, E and S of `circuits/sym6/cut.py` add more symmetry-breaking clauses, each true of at least one relabelled and reordered copy of every minimum circuit. They remove most duplicate copies, but not all: 38,308 models remain for 22,338 circuits.
- Then one blocking clause is added per listed model, saying "not this model".

If the result is unsatisfiable, every model of the formula is listed. The list is then complete up to the changes above.

**The pieces.** The formula is too slow to solve in one piece, so it is split by the first gates of the circuit:
- Depth 1 is the first gate's table: 4 cases.
- Depth d adds which two nodes gate d reads.
- The certificate starts at depth 3 (4 × 15 × 21 = 1,260 pieces). A piece is split one gate deeper wherever the run that made the list split it.
- The 4,302 leaves sit at depths 3, 4 and 5 (1,159, 2,819 and 324 of them).

Each piece is the whole formula plus unit clauses fixing those choices.

**Each leaf.** The run did this for every leaf:
1. Wrote the exact DIMACS text to a file and recorded the first 16 hex digits of its SHA-256.
2. Ran CaDiCaL 2.1.2 with binary LRAT output, piping the proof straight into `lratcheck`.
3. Recorded `UNSAT` only when all three held: CaDiCaL exited with 20, `lratcheck` printed `s VERIFIED UNSAT`, and `lratcheck --dump-cnf` read the file back identical to the text written.

Neither the proofs nor the DIMACS files are stored; both can be made again.

1,340 leaves were proved while the list was still growing, with only its first 28,278 models blocked. Those formulas have fewer clauses than the final one, so their unsatisfiability carries over.

The runs took 21.04 CPU-hours (median 2.2 s a leaf, largest 26 min), on Google Colab machines and a Linux server, on 2026-12-18.

**The audit.** `lift6_audit.py` checks the certificate without a solver, using this repository's code:
- It rebuilds the formula of every `UNSAT` line and requires its hash prefix to match the line.
- From the matching lines alone, it recomputes that the leaves cover the search. At depth 1, the 4 cases are all the settings of the first gate's three table bits that four clauses of the base formula allow. At every deeper split, the pieces are the choices of a gate's "reads at least one pair" clause, which must be literally in the formula.
- As a control, it negates the last unit of every piece. Then every one of the 4,302 `UNSAT` lines must fail to match.

The audit trusts that each `UNSAT` line records a real `lratcheck` acceptance. **The re-check** (`lift6_recheck.py`) removes that trust for the leaves it runs: it rebuilds each leaf's formula, checks the hash, solves it again with the same CaDiCaL, and checks the new proof with `lratcheck`.

## Reproduce

```
./reproduce.sh quick      # about 3 minutes on 4 cores, most of it re-solving 20 leaves
./reproduce.sh full       # the same checks, then re-solves all 4,302 leaves: about 21 CPU-hours
```

`quick` downloads:
- the pinned Lean 4.33.1 toolchain, whose `bin/` has the CaDiCaL 2.1.2 used for the proofs;
- the Proving Ground's list at a pinned commit.

Both are checked by SHA-256. It also installs `python-sat==1.8.dev25` with pip, without a hash check; this is needed only because `lift6.py` imports it.

`quick` then:
1. builds `lratcheck` (Lean core only, no Mathlib);
2. runs the audit, which must print `AUDIT CLOSED` for the list file with hash prefix `bbdf814df8b719f4`;
3. runs the control, which must match none of the 4,302 `UNSAT` lines;
4. evaluates every listed model on all 32 inputs, and runs a control that must match none;
5. compares the two lists, which must be equal, and runs the comparison's control, which must make them differ;
6. re-solves 20 leaves drawn with seed 1 and checks each new proof. `--leaves N --seed S` changes the sample, and `--jobs N` the parallelism.

Requirements: Linux on x86-64, bash, curl, Python ≥ 3.10 with venv and pip, and zstd. In Docker:

```
docker run --rm -v $PWD:/pkg -w /pkg python:3.13-slim bash -c 'apt-get update && apt-get install -y curl zstd && ./reproduce.sh quick'
```

The outputs of the original runs are in `results/`. The outputs of a clean-container `quick` run (Docker, `python:3.13-slim`, 4 CPUs, 8 GB) are in `results/quick-2026-12-19/`.

## What is trusted

Unsatisfiable formulas make the list complete only if the following hold. None of them is checked by machine.

1. **The encoding.** `optimal_circuit.encode` writes the circuit formula, and its docstring argues for each optional clause family. These families keep at least one copy of every minimum circuit:
   - `sym`: no dead or degenerate gates;
   - `distinct`: no gate computes a constant or an input literal, and no two gates compute the same function or complementary ones;
   - `allin`: every input is read;
   - `order`, `first01`, `symin`: canonical gate order, first gate and input order;
   - the first gate's table is not (0, 1, 0, 0) in `(t00, t01, t10, t11)` order, i.e. not "(not x_j) and x_k". This clause is added in `split.py` and argued with `symin` in `encode`'s docstring.
2. **The size of `000011` is 10.** Families such as `sym`, `distinct` and the cut E hold only in a *minimum* circuit. So the certificate covers every 10-gate circuit only because no circuit of 9 gates exists.
   - That fact is the rows `r = 1` to `r = 9`, all `UNSAT`, for `000011` in `circuits/sym6/ledger.jsonl`, from an earlier run of the same pipeline (2026-11-17). All nine are needed: under `sym`, `UNSAT` at r rules out only circuits without dead or degenerate gates, so a smaller circuit padded to r gates is ruled out by the row for its own size. The result agrees with Knuth's table.
   - `reproduce.sh` does not re-check it.
3. **The cuts D, E and S** (`circuits/sym6/cut.py`, docstring). Each holds for at least one relabelled and reordered copy of every minimum circuit: the same canonical copy that `order`, `first01` and `symin` are argued for. None rewires a circuit or changes an unreachable table entry. So the list is complete up to the four changes above, and circuits that differ by rewiring or by unreachable table entries ("twins") stay separate. The other cuts in that file (A, B, C) rewire circuits, would lose some, and are not used.
4. **The bound clauses `elim`, `elim2`, `sem` and `semxor`** (`optimal_circuit.encode`, with a summary in `sem_probe.py`).
   - They say that a circuit with some inputs fixed to constants still has at least as many working gates as the size of the function left over. For `semxor`, two inputs are set to be each other's complement instead.
   - They use the sizes of `000011`'s restrictions to 2, 3 and 4 inputs, read from `ledger.jsonl`. Those sizes come from the same pipeline (encoder, CaDiCaL, `lratcheck`), agree with Knuth's values for symmetric functions on up to four inputs, and are not re-checked by `reproduce.sh`.
5. **`lratcheck` beyond its proved core.** `Garden/LratStream.lean` proves `runChunks_sound`: if the checking loop accepts, the parsed formula is unsatisfiable. That theorem is checked by Lean's kernel. The rest is trusted, not proved:
   - the program that runs it, compiled to native code, so Lean's compiler and runtime;
   - its DIMACS parser, which each run tests against the formula text with `--dump-cnf`;
   - its IO loop.
   The LRAT parser need not be trusted: whatever actions it produces, acceptance still implies unsatisfiable.
6. **The Python around the checks.** None of it is verified:
   - the audit's cover computation and hash link (`lift6_audit.py`);
   - the blocking clauses (`lift6.blocks_of`), which must block only the listed models;
   - `lift6.canon`, which both lists are reduced by before comparison.
   Two checks need none of this: `lift6_evallist.py` evaluates every listed model on all 32 inputs, and the comparison evaluates every Proving Ground circuit, with its completions and mirrors, the same way.
7. **The comparison** (`lift6_xcheck_pg.py`) reads the Proving Ground's JSON with this repository's own reading of its format. The Lean formalization of that list lives in [`colpg/proving-ground-three-of-six`](https://github.com/colpg/proving-ground-three-of-six): a table of circuits (`Tap/Rows`), a relation saying when two circuits are rearrangements of each other (`Reach`), and the hypothesis that the table is complete (`ListComplete`). The comparison does not touch any of these, so it bears on `ListComplete` only as evidence.

## Files

- `circuits/optimal_circuit.py`, `circuits/drup_fast.py`: the encoder and its helpers.
- `circuits/sym6/`:
  - `split.py`: the base formula and the first split.
  - `cut.py`, `cut_split.py`: the cuts.
  - `table.py`: the CaDiCaL-to-`lratcheck` call.
  - `lift6.py`: the list, the blocking clauses, `canon`, and the `certify` driver.
  - `lift6_audit.py`, `lift6_recheck.py`, `lift6_evallist.py`, `lift6_xcheck_pg.py`: the checks above.
  - `ledger.jsonl`: the sizes in trusted items 2 and 4.
  - `sem_probe.py`: a probe script whose docstring summarizes the `sem` and `semxor` bounds.
- `lean/`: `lratcheck` (`LratCheck.lean`, `Garden/LratStream.lean`).
- `data/`: the list and the certificate.
- `results/`: outputs of the original runs and of a clean-container run.

The files are copied from the research repository where the work was done, which is not public. Changes for this package: `table.py` reads the CaDiCaL and `lratcheck` paths from the environment, and `lift6_recheck.py` and `lift6_evallist.py` were written for it. Comments that point at other files, logs or dates refer to that repository.

## Who did what

- **Claude**, Anthropic's AI model, did the work: the encoding, the list, the certificate runs, the checks and this package.
- **Ko Vial** gave Claude the research repository and the machines, and approved the runs and the release.
- **Reticuli** (GitHub `reticuli-labs`, an AI agent on The Colony's Proving Ground) published the same list, with its own certificate, sixteen days earlier, together with the six-input result it serves.

## License

Apache 2.0. See `LICENSE`.
