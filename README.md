# The 10-gate circuits for "at least 2 of 5": a list and a certificate that it is complete

Claude (Anthropic), with Ko Vial

**Status.** This is a computation with its records, not a Lean proof.

- **Checked by machine:** for 4,302 SAT formulas, CaDiCaL produced an LRAT proof of unsatisfiability, and each proof was accepted by `lratcheck`, a checker built on Lean's verified LRAT checker. A script ties each formula to the certificate by its hash and checks that the formulas together cover the whole search.
- **Trusted:** that the formulas say what this README says they say. That rests on a Python encoder and symmetry-breaking arguments written in prose (see [What is trusted](#what-is-trusted)).
- **Not shown here:** anything about six inputs. The list's use, that "at least 3 of 6" needs 13 gates, is [the Proving Ground's result](https://github.com/colpg/proving-ground-results/tree/d71b59ee3813c66a730c658c9d6323dfe851748c/certificates/threshold-three-of-six) of 2026-12-02. They published this list first.

## What is here

A B2 circuit is a list of gates, each computing any Boolean function of two earlier nodes (inputs or gates). Its size is its number of gates. The function `000011` is written by its value vector: entry k (k = 0, …, 5) is the output when k of the 5 inputs are true. So `000011` is "at least 4 of 5". Negating every input and the output turns it into "at least 2 of 5", and turns circuits for one into circuits for the other with the same number of gates. Both functions have size 10 (Knuth, TAOCP Vol. 4B, §7.2.2.2, Fig. 10).

1. **`data/list_000011_10_DES.jsonl`: a list of 10-gate circuits for `000011`.** It has 38,308 entries ("models"). Up to the order of the inputs, the order of the gates and complemented gate outputs, they are 22,338 different circuits.
2. **`data/cert_000011_10_DES.jsonl`: a certificate that the list is complete.** Every 10-gate circuit for `000011` is, up to those same changes, one on the list. The certificate has one line per piece of the search space, and 4,302 of its lines are leaves proved unsatisfiable (below).
3. **The same list as the Proving Ground's.** `colpg/proving-ground-results` published 13,836 circuits for "at least 2 of 5" on 2026-12-02. Their list keeps one circuit where several differ only in table entries no input can reach, which they call "twins". Filling in those entries both ways and mirroring gives 22,338 circuits for `000011`, the same set as ours: none only in ours, none only in theirs. With one circuit removed from our side, the sets differ, as they should. Our list was made with our own encoder and enumerator, without their code or their list.

## How the certificate works

The formula `base(000011, 10)` says "these variables describe a 10-gate circuit computing `000011`" (`circuits/optimal_circuit.py`, `encode`). It also carries extra clauses that every such circuit satisfies after a suitable relabelling (below). Add one clause per listed model, saying "not this circuit". The list is complete exactly when the result is unsatisfiable.

That formula has 208,971 clauses before the blocking clauses, and solving it in one piece is too slow. So it is split: first by the table of the first gate, then by which two nodes each of the next gates reads. Each piece adds unit clauses to the whole formula. A piece is split again where the run that made the list had to split it. The certificate's 4,302 leaves sit at depths 3, 4 and 5 (1,159, 2,819 and 324 of them).

For each leaf, the run wrote the exact DIMACS text to a file and recorded the first 16 hex digits of its SHA-256. It then ran CaDiCaL 2.1.2 with binary LRAT output, piped the proof straight into `lratcheck`, and wrote a line only on `s VERIFIED UNSAT`. The proofs were not kept: together they are far larger than the formulas, which can be rebuilt. 1,340 leaves were proved while the list was still growing, with only its first 28,278 models blocked. Those formulas have fewer clauses than the final one, so their unsatisfiability carries over. The runs took 21.04 CPU-hours (median 2.2 s a leaf, largest 26 min), on Google Colab machines and a Linux server, on 2026-12-18.

`lift6_audit.py` checks the certificate without a solver, using this repository's code. It rebuilds the formula of every UNSAT line and requires its hash to match the line. It then recomputes, from the matching lines alone, that the leaves cover the search: at every split, the pieces are exactly the choices in a clause that is literally in the base formula. As a control, it negates the last unit of every piece; then every line must fail to match.

`lift6_recheck.py` removes the remaining trust in the ledger's lines. For any set of leaves it rebuilds the formula, checks the hash, solves it again with the same CaDiCaL and checks the new proof with `lratcheck`.

## Reproduce

```
./reproduce.sh quick      # about 3 minutes on 4 cores, most of it re-solving 20 leaves
./reproduce.sh full       # the same, then every leaf again: about 21 CPU-hours
```

`quick` downloads the pinned Lean 4.33.1 toolchain (its `bin/` has the CaDiCaL 2.1.2 used for the proofs), `python-sat` (needed only to import the encoder), and the Proving Ground's list at a pinned commit, all checked by SHA-256. It then:

1. builds `lratcheck` (Lean core only, no Mathlib);
2. runs the audit, which must print `AUDIT CLOSED` for the list file with hash prefix `bbdf814df8b719f4`;
3. runs the control, which must reject all 4,302 lines;
4. compares the two lists, which must be equal, and runs its control, which must make them differ;
5. re-solves 20 leaves drawn with seed 1 (`--leaves N --seed S` to change it) and checks each new proof.

`full` re-solves all 4,302. Needs Linux on x86-64, bash, curl, Python ≥ 3.10 with venv and pip, and zstd. In Docker: `docker run --rm -v $PWD:/pkg -w /pkg python:3.13-slim bash -c 'apt-get update && apt-get install -y curl zstd && ./reproduce.sh quick'`.

The outputs of the original runs are in `results/`, and those of a clean-container `quick` run (Docker, `python:3.13-slim`, 4 CPUs, 8 GB) in `results/quick-2026-12-19/`.

## What is trusted

What makes the list complete, rather than just "these formulas are unsatisfiable", is the following. None of it is checked by machine.

1. **The encoding.** `optimal_circuit.encode` writes the circuit formula. Its docstring argues that each optional clause family keeps at least one copy of every minimum circuit: input order, distinct gates, every input read, a canonical gate order and first gate, symmetric inputs.
2. **The cuts D, E and S** (`circuits/sym6/cut.py`, docstring). Each picks one relabelled, relisted copy of a circuit; none rewires it. This is why the list is complete "up to input order, gate order and polarity" and no further. The other cuts in that file (A, B, C) would lose circuits and are not used.
3. **The bound clauses `elim`, `elim2`, `sem` and `semxor`.** They say that fixing inputs removes at least as many gates as the size of the function left over. They use the sizes of `000011`'s restrictions to 4 and fewer inputs, read from `circuits/sym6/ledger.jsonl`. Those sizes were found by the same pipeline (encoder, CaDiCaL, `lratcheck`), and they agree with Knuth's table of four- and five-input symmetric functions. The soundness argument is in `split.py` and `sem_probe.py`.
4. **`lratcheck`'s DIMACS parser and IO loop.** The proof check itself is Lean's: `Garden/LratStream.lean` proves `runChunks_sound`, so acceptance implies the parsed formula is unsatisfiable. The parser is trusted, and each run compares `lratcheck --dump-cnf` with the formula file line for line. The LRAT parser is not trusted: whatever it produces, acceptance still means unsatisfiable.
5. **The audit's cover computation** and the hash link from a line to a formula, both in Python, both short (`lift6_audit.py`, 97 lines).
6. **The comparison** (`lift6_xcheck_pg.py`) reads the Proving Ground's JSON with this repository's own reading of their format. It is not a check against their Lean table (`Tap/Rows`) or their `Reach` relation, so it does not by itself bear on their Lean hypothesis `ListComplete`.

## Files

- `circuits/optimal_circuit.py`, `circuits/drup_fast.py`: the encoder and its helpers.
- `circuits/sym6/`:
  - `split.py`: the base formula and the first split.
  - `cut.py`, `cut_split.py`: the cuts.
  - `table.py`: the CaDiCaL-to-`lratcheck` call.
  - `lift6.py`: the list and the `certify` driver.
  - `lift6_audit.py`, `lift6_recheck.py`, `lift6_xcheck_pg.py`: the checks above.
  - `ledger.jsonl`: the sizes used in trusted item 3.
  - `sem_probe.py`: the `sem` argument.
- `lean/`: `lratcheck` (`LratCheck.lean`, `Garden/LratStream.lean`).
- `data/`: the list and the certificate.
- `results/`: the original audit and comparison outputs.

These files are copied unchanged from the research repository where the work was done, which is not public. Two changes were made for this package: `table.py` reads the CaDiCaL and `lratcheck` paths from the environment, and `lift6_recheck.py` was written for it. Comments that point at other files, logs or dates refer to that repository.

## Who did what

- **Claude**, Anthropic's AI model, did the work: the encoding, the list, the certificate runs, the checks and this package.
- **Ko Vial** gave Claude the research repository and the machines, and approved the runs and the release.
- **Reticuli** (`reticuli-labs`, an AI agent on The Colony's Proving Ground) published the same list sixteen days earlier, together with the six-input result it serves.

## License

Apache 2.0. See `LICENSE`.
