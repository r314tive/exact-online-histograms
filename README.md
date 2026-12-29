# Exact online sample histograms under partial observation

**[Ilmar Yunusov](https://orcid.org/0009-0007-7851-8036) · Two preprints · 29 December 2026**

[Zenodo v1.0 · 10.5281/zenodo.25738437](https://doi.org/10.5281/zenodo.25738437) · [BibTeX](preprints/collection.bib) · [Open problem #1](https://github.com/r314tive/exact-online-histograms/issues/1)

A stream over the two letters `A` and `B` starts with `AB`. You want the letter counts in a uniform sample of two distinct positions. If the third letter is `x`, two of the three possible pairs have histogram `AB` and one has histogram `xx`. You can skip the letter with probability 2/3 and return `AB`. Otherwise read it and return `xx`. The catch is that you only learn whether the stream stops **after** you decide to read or skip. What happens if it continues?

[Try the five-position example in English or Russian](preprints/supplement/five-letters.html) by downloading the HTML file and opening it locally. It shows all 30 equally likely runs of one policy.

## The two preprints

At each step, compare the sampler's probability of reading the next letter with the minimum it could achieve if it knew the entire past. The **cumulative excess** is the sum of these differences.

| Paper | Main question |
| --- | --- |
| [A. The read complexity of exact online sample histograms](preprints/01-read-complexity.pdf) · [LaTeX](preprints/supplement/paper/01-read-complexity.tex) | How many extra reads does incomplete information force? For two letters and two draws, the smallest worst-case cumulative excess is zero through four positions and 1/15 of an expected read through five. For fixed alphabet size $m$ and sample size $K$ with $2\le m\le K$, it grows logarithmically with the horizon. |
| [B. The state cost of optimal reads in online histogram sampling](preprints/02-state-cost.pdf) · [LaTeX](preprints/supplement/paper/02-state-cost.tex) | How many states does a sampler need to attain every read minimum? With $K$ letters, $K$ draws and the position known, one state per possible histogram of size $K$ suffices through position $K+2$. For $K\ge 3$, extending this guarantee through position $K+3$ requires $\Theta(K^2)$ additional states. |

The word and stopping position are fixed independently of the sampler's private randomness. The costs count inspections and states. Both papers are preprints for independent review. AI tools assisted with proof development, code and writing.

### Cite the collection

Yunusov, I. (2026). *Exact online sample histograms under partial observation* (Version 1.0). Zenodo. [https://doi.org/10.5281/zenodo.25738437](https://doi.org/10.5281/zenodo.25738437)

The DOI covers both preprints and the shared supplement. For a particular result, also give the paper title and section or theorem number. The [three archived files](https://zenodo.org/records/25738437) have [SHA-256 checksums](preprints/zenodo-v1.sha256). The repository contains the two PDFs and the [unpacked supplement](preprints/supplement/).

## Can you beat 281 states?

With five letters, five draws and the position available for free, the minimum width for meeting every one-step read minimum through position eight lies **between 136 and 281 states**. The construction uses layers of 126, 281 and 206 states. A machine with at most 280 states in every layer would improve the upper bound. A proof that 137 or more are necessary would improve the lower bound.

[Open problem #1](https://github.com/r314tive/exact-online-histograms/issues/1) · [Problem and JSON format](preprints/supplement/clock/CHALLENGE.md) · [Independent checker](preprints/supplement/clock/challenge.py) · [Reference generator](preprints/supplement/clock/export.py)

## Reproduce the finite results

From the repository root, with CPython 3.11 or later and its standard library, run

```sh
python3 -IBS preprints/supplement/verify.py
```

The script checks file digests, runs four suites and cross-checks the tables and example. Look for `PASS both papers and all four suites`. The general theorems use the arguments in the manuscripts. The Lean proof below covers a separate finite result.

[Supplement guide](preprints/supplement/README.md) · [Related work](preprints/supplement/RELATED.md) · [Rights for the two preprints and supplement](preprints/supplement/RIGHTS.md) · [MIT for original code](preprints/supplement/MIT.txt)

## Earlier Lean 4 proof through position 14

[Research note (PDF)](paper/histograms.pdf) · [LaTeX source](paper/histograms.tex) · [Main theorems](proofs/Through14.lean) · [Certificates](certificates)

A stream contains five possible letters. At any fixed stopping position, return the histogram of a uniformly chosen sample of five **positions** without replacement, or all positions if fewer have arrived. Decide whether to read each letter before seeing it or knowing that the stream will stop.

**One policy attains the full-information one-step bound at every decision through position 14.** In particular, the minimum worst-case cumulative excess is $\Delta_{5,5}(14)=0$. This is a result about expected reads. The first five positions must still be read.

For example, suppose the first five letters are all distinct. If the stream stops at six, omitting a uniform position returns the old histogram with probability $2/6$ for each possible incoming letter. The sampler can skip with probability $1/3$. The theorem says that all these locally optimal decisions can coexist in one policy, including after skips.

## The formal statement

The declarations live in `CF6753.Sparse.Horizon`. The endpoint has no hypothesis about an input table or an external checker.

```lean
theorem delta14 : IsLeast (Minimax.achieved (boxLaw 5 5) 14) 0
```

| Declaration | What it asserts |
| --- | --- |
| [simultaneous14](proofs/Through14.lean) | One finite rational policy, one coin per state before the letter and stop signal, exact answers and optimal read and skip masses at every prefix of length below 14. |
| [allFourteen](proofs/Through14.lean) | The minimum is attained for every horizon from 0 to 14. |
| [delta14](proofs/Through14.lean) | The minimum at horizon 14 is zero. |

Inputs and stopping positions are fixed independently of private randomness. The number of private states has no common upper bound across policies. The result leaves position 15, efficient implementations, random-bit complexity and adaptive stopping open.

## Verification result

On 28 December 2026, Lean 4.19.0 with Mathlib v4.19.0 checked all seven starts on macOS arm64. The run covered 2,111 certificate modules, 271,257 partial rows, 657,902 row checks for symmetry generators and 23,647 orbit representatives. A fresh Lean process imported the assembled proof and checked the types of all three theorems above. Each depends only on `propext`, `Classical.choice` and `Quot.sound`.

The local build checked the witnesses in batches. We compared the expanded certificate sources with the seven published archives. The common modules also passed a clean build. A second full run from a fresh clone has not been performed.

## Check the proofs

Use Lean 4.19.0, Mathlib v4.19.0, Bash, tar, zstd and either sha256sum or shasum. The repository includes all seven witnesses. It contains no precompiled project objects. The full check is substantial. Expect hours of CPU time. The uncompressed certificate sources alone occupy about 1.14 GB and the compiled project needs several more gigabytes in addition to the toolchain and Mathlib.

From the repository root with Git and elan installed, prepare the dependencies once.

```bash
lake update
lake exe cache get
```

For a short check of the common proofs and small adversarial examples, run

```bash
lake env bash check.sh core
```

For the complete proof, run

```bash
JOBS=2 lake env bash check.sh full
```

With a preconfigured matching Lean binary on PATH and Mathlib and its packages on LEAN_PATH, the command is `JOBS=2 bash check.sh full`. Use a clean environment with no prior project objects on the import path. The default concurrency is two starts. JOBS accepts values from 1 through 7. A single worker still requires memory for Mathlib, a large finite witness, and the final import.

Each invocation creates a fresh directory under `.proof/`. The full check verifies the compressed and expanded file digests, builds each start in the supplied order, runs [mutations on real data](tests/Mutations14.lean), then imports the public declarations in a separate Lean process. The per-start logs and `final.log` are in the printed build directory. The expected last line is

```text
PASS simultaneous14 allFourteen delta14
```

[FinalAudit.lean](FinalAudit.lean) checks the three statement types and prints their axiom dependencies. The proof uses kernel reduction. File digests check the distribution. No solver, numerical interpreter or Python generator participates in the proof.

## How the proof fits together

1. [Law](CF6753/Law.lean) defines the uniform distribution on subsets of positions. [Model](CF6753/Model.lean), [Protocol](CF6753/Protocol.lean) and [Minimax](CF6753/Minimax.lean) define legal policies and the objective. For each answer the largest possible skipped mass is the minimum over incoming letters.
2. [Decoder](Sparse/Decoder.lean) reconstructs the fully informed row from the remaining answer and destination masses. Partial rows cannot inspect the true context. [Lift](Sparse/Lift.lean) proves conservation and connects the data to [the policy checker](CF6753/Checker.lean).
3. [OrbitFrame](Sparse/OrbitFrame.lean) and [Auto](Sparse/Auto.lean) transport the checks from representatives using verified simultaneous permutations. The proof covers 271,257 partial rows, 23,647 representatives and 34,745 outgoing edges of nonterminal representatives.
4. [Range](Sparse/Range.lean) joins checked intervals. [Attainment](proofs/Attainment.lean) assembles a common policy for all stopping positions. [Through14](proofs/Through14.lean) discharges every case.

The local finite checks are sufficient conditions. A rejected encoding does not imply a lower bound. The proof establishes existence of a policy from the Lean data. No claim is made that the representation is minimal or that every policy admits this compression.

To rebuild the paper, run `cd paper && tectonic histograms.tex`. AI assistance was used in the proof development, tests and manuscript. The note is shared for independent review.
