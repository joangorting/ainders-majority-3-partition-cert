# The smallest 2-edge-coloured graph without a majority 3-partition has 11 vertices

**Author:** Anders Houlberg, Ainders Math Lab, Copenhagen, Denmark (ORCID 0009-0001-5943-3957)
**Licence:** MIT, for the complete archive including the paper (`LICENSE`)
**Paper:** `paper/paper.pdf`

A *majority 3-partition* of a graph with edges in two colours splits the vertices into three classes such that, for each colour separately, every vertex has at least as many neighbours outside its class as inside it.

**Result (computer-assisted).** The largest N such that every 2-edge-coloured graph on N vertices has a majority 3-partition is **N = 10**. This answers Problem 7.1 of J. Bang-Jensen, F. Pirot and A. Yeo, *Vertex-partitions of 2-edge-colored graphs*, arXiv:2508.18957. Their example without such a partition has 147 vertices; the one here has 11.

| Part | How it is shown | Status |
|---|---|---|
| N ≤ 10 | explicit graph `graph/graph11.txt` | proof by hand in the paper; also two enumeration programs |
| N ≥ 6 | all graphs on 1 to 6 vertices | enumeration |
| N ≥ 9 | first proof and second proof | two separately written formula programs, checked solver proofs |
| N ≥ 10 | first proof and second proof | the same. The full mode solves every leaf of the first proof again. The leaves of the second proof at order 10 were solved once in the lab and are recorded here |

The lemmas are proved by hand. Nothing is formalised in Lean or another proof assistant.

## Run the check

Needed: Python 3.8 or newer (standard library only), a C and a C++17 compiler, and the SAT solver [CaDiCaL](https://github.com/arminbiere/cadical) (tested with 3.1.1) as `cadical` on the `PATH` or in `CADICAL=/path`. If `lrat-check` from [DRAT-trim](https://github.com/marijnheule/drat-trim) is on the `PATH`, it is used as a further proof checker. To use another copy, set `LRAT_CHECK=/path`; if this is set and is not a program, the script stops with an error.

```sh
sh verify_all.sh quick        # a few minutes
sh verify_all.sh full         # about 2 hours with 2 threads
```

**Quick mode**
1. compares every file with `MANIFEST.sha256`;
2. tests all 3^11 maps for the 11-vertex graph (and for seven further bad graphs on 11 vertices) with two programs;
3. enumerates all graphs with 1 to 6 vertices;
4. checks that the first formula program accepts a real bad graph at order 11;
5. derives the case lists again, writes every formula again, and walks through every split tree: a missing, duplicated, superfluous or altered case is an error, and an open case of the second proof is reported as open;
6. solves a random sample of leaves of both proofs and has the new proofs checked.

It does *not* prove N ≥ 10 on its own, because most leaves rest on the shipped records.

**Full mode** does steps 1 to 5 and then solves every leaf of the first proof (939 leaves of orders 7 to 10 and one formula for Lemma 4) and of orders 7 to 9 of the second proof (536 leaves) again. A leaf counts only if the solver reports UNSAT and its proof is accepted by `tools/lrat_check.cpp`, and by `lrat-check` if installed.

**Order 10 of the second proof** (135265 leaves) has another status:

| What | Where |
|---|---|
| solved once, each proof accepted by `lrat-check` and by an earlier version of our checker | in the lab, about 125 hours of solver time; the log of that run is not in the package. There the checkers read the formula from the file that the solver had read |
| split trees complete, every leaf formula written again and equal by SHA-256 | quick and full mode |
| solved again | a small random sample in quick mode; all leaves only with `sh verify_all.sh full --second-order-10` (days) |
| only recorded | that the leaves outside the sample are unsatisfiable, unless you use that option |

An interrupted full run can be continued with `--log FILE --resume`. The script checks the form of the log and that every line is a leaf of this run with the same formula hash; a log of other records is refused before anything is solved. It cannot check that the leaves were really solved, so it **trusts the log**: a forged log would be believed. Therefore a resumed run never prints `FULL CHECK PASSED`. It prints `RESUMED RUN FINISHED ... This is NOT a full check` and ends with exit code 3.

### The shipped log of a full run

The full mode was run once from start to end on the final programs and records: all 940 + 536 formulas were refuted again and both checkers accepted every proof (5426 seconds with 2 threads). The output is `logs/full_run.log`, and `logs/full_run_leaves.jsonl` has one line for each leaf (case, path, hash of the formula, hash of the proof, solver seconds).

How to see that this log belongs to these files:

```sh
python3 tools/check_log.py
```

The log states the SHA-256 of every program, test, record and graph file of the run (under "1. Files") and, near the end, the SHA-256 of the leaf list. `check_log.py` compares all of these with the files in the package. It checks that the log is the output of exactly one full run that passed, and it compares the leaf list with the records leaf by leaf. You can also do it by hand: the lines under "1. Files" must occur in `MANIFEST.sha256`. The log says "36 files agree with MANIFEST.sha256", because the folder `logs/` did not exist yet. After the run only texts changed: the paper, `README.md`, `AUTHORS.md`, `CITATION.cff`, the manifest, and the new folder `logs/`.

A log is a record, not a proof. It could be invented. To check the result, run the full mode yourself.

Options: `--jobs K` (threads, default 2), `--sample K` and `--seed S` (quick), `--log FILE` (full: write the leaf list; the file must not exist yet) and `--resume` (full: continue an interrupted run, see above), `--second-order-10` (full: also all 135265 leaves of order 10 of the second proof). Each thread needs up to about 260 MB of temporary disk space, because a proof is copied before it is checked. `PYTHON_OPTIONS=-O` works too; no check uses `assert`.

## The two proofs and their scope

| | First proof (`first_proof/`) | Second proof (`second_proof/`) |
|---|---|---|
| Written | together with the lemmas | separately, in the audit |
| Case split | sizes (a, b, r) of largest good sets; cell matrices; small colour degrees | cell matrices for every graph |
| Orders 7, 8, 9 | complete, 17 cases, 20 leaves | complete, 12 cases, 536 leaves |
| Order 10 | complete, 32 cases, 919 leaves | complete, 16 cases, 135265 leaves |
| Open | nothing | nothing |

Both use four lemmas proved by hand: the parity normal form (Lemma 1), the degree lemma (Lemma 2), and Lemmas 3 and 7. Both also use the maximum cut argument, the enumeration of orders 1 to 6, and, in this package, the same solver, proof checkers and verification script. Separate are the case split and the formula programs.

## Files

| Path | Content |
|---|---|
| `paper/` | LaTeX source and PDF |
| `graph/graph11.txt` | the graph: number of vertices, then lines `u v colour` |
| `graph/graph11_case.txt` | the same graph (it is in parity normal form), with colours and vertices named as in its case (5,4,1); for step 4 |
| `graph/bad11_2.txt` to `bad11_8.txt` | seven further graphs on 11 vertices without a majority 3-partition, with 27 to 31 edges (two with 27). `bad11_4` is `graph11` and `bad11_7` is `bad11_3` with other names |
| `graph/graph10.txt` | a graph on 10 vertices with exactly one majority 3-partition, up to the names of the classes |
| `first_proof/encode.py`, `good_triple.py` | from case to formula |
| `first_proof/leaves.jsonl` | split trees; for each leaf the hashes of formula and proof |
| `second_proof/encode2.py` | from case to formula, written separately |
| `second_proof/leaves_7_to_9.jsonl` | split trees and formula hashes, orders 7 to 9 |
| `second_proof/trees_10.txt` | the same for order 10 in a compact form: `case NAME` or `open NAME`, then the nodes of the tree, each before its children. `S y` is a split on variable y (first y false, then y true); `L HASH BYTES SECONDS` is a leaf: hash of its formula, size of its proof, solver time |
| `tools/` | verifier, proof checker, enumeration programs, manifest, `check_log.py`; `import_second.py` wrote `trees_10.txt` from the raw records of the lab, which are not in the package |
| `logs/` | output and leaf list of the full run |
| `tests/run_tamper_tests.py` | more than 150 damaged inputs that must be refused, among them a solver that overwrites the formula, a linked folder, records used as a log, and raw records with a missing leaf; also what the proof checkers do *not* look at |
| `tests/test_encoder.py` | the formulas of both proofs, taken by their real names, on real graphs: 16 of 28 cases (a,b,r), among them four with r = 2; 7 of 18 classes of small colour degrees; Lemma 4; all 28 formulas of the second proof; a negative control for Lemma 7; eight bad graphs of order 11 |
| `tests/graphs_first.txt`, `graphs_second.txt` | test graphs for it |
| `tests/test_cells.py` | formulas of Section 6 against the definitions, in both directions, and six deliberate errors that must be noticed |
| `tests/test_hand_proof.py` | steps of the hand proof |

Tests: `python3 tests/run_tamper_tests.py` (a few minutes), `python3 tests/test_encoder.py` (about two minutes), `python3 tests/test_cells.py` (about a minute), `python3 tests/test_hand_proof.py`.

The proof files (about 49 GB for the first proof, about 2.7 TB for order 10 of the second) are not included. The full mode produces those that it needs again and deletes each one after checking.

## What must be trusted

The hand proofs in the paper; that the formula programs express the cases (tested and read, not formally proved); the verifier; the proof checker, compiler and computer.

**What the proof checkers check.** `tools/lrat_check.cpp` goes through a proof up to the first empty clause. It refuses the proof if a step up to there does not follow by unit propagation along its hints, also if no later step uses it. It does not look at hints after the conflict of a step, or at anything after the first empty clause; the refutation is complete without them. So "accepted" means that the formula is refuted, not that every character of the proof file is correct. `lrat-check` ignores hints after a conflict too. The version that we used (source of December 2026) also has a gap: it accepts the empty clause as the last step even if its hints give no conflict, and so it accepts a false proof of a satisfiable formula. `tests/run_tamper_tests.py proofs` shows this for the installed version. So `lrat-check` cannot replace `tools/lrat_check.cpp`; it is an additional check of the other steps. Our checker is always used.

**The solver need not be trusted, as long as the script and our checker are right.** The solver could write to the file from which it reads the formula. So after it has ended, the script writes the formula again from memory into a new folder whose name the solver was not given, compares the hash, copies the proof there, and gives these two files to both checkers. A leaf is also refused if the solver changed its own input file. This covers a solver that gives a wrong answer, writes a wrong proof, or overwrites the formula.

**A hostile program is not covered.** A program with full rights on the machine could keep running in the background, look for the new folder, or replace the script, the checkers or the logs. Use a solver from a source you trust not to attack your computer.

## Use of AI systems

See `AUTHORS.md`.
