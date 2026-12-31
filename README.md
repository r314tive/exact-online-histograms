# Exact online sample histograms under partial observation

[Ilmar Yunusov](https://orcid.org/0009-0007-7851-8036) · [Papers A–B](https://doi.org/10.5281/zenodo.25738437) · [Papers C–F](https://doi.org/10.5281/zenodo.25758249) · [179-state solution](#the-179-state-machine)

Much of the mathematical development, proof construction, implementation and writing was carried out using AI. Human review is limited. Selected results have been formally verified in Lean. The materials are shared for independent review, without ongoing maintenance or support commitments.

A sampler sees a stream one letter at a time. At each position it chooses whether to read the letter **before** learning the letter or whether the stream stops there. At a stop after $n$ letters it must return the histogram of a uniform sample of $\min(n,K)$ positions without replacement, where $K$ is the sample size. The input and the stop are fixed independently of the sampler's private randomness.

For example, take two draws from a stream over `A` and `B` that starts with `AB`. If the next letter is `x`, two of the three possible pairs have histogram `AB` and one has histogram `xx`. Skip with probability 2/3 and answer `AB`. Otherwise read and answer `xx`. Can the sampler keep making optimal decisions if the stream continues?

[Five-position example, English and Russian](preprints/supplement/five-letters.html) · Download the HTML file and open it locally to inspect all 30 equally likely runs.

## Six preprints

**Read excess** is the difference between the probability of reading a letter and the smallest probability possible with the entire past known. Cumulative excess sums these differences. With the position given for free, **width** counts the largest number of private states in a single layer. Paper C also studies machines with no free clock. Any time information they retain counts as private state.

| Paper | Result |
| --- | --- |
| [A. The read complexity of exact online sample histograms](preprints/01-read-complexity.pdf) | With two letters and two draws the minimax cumulative excess is zero through four positions and 1/15 at five. For fixed alphabet size $m$ and sample size $K$ with $2\le m\le K$, it grows logarithmically with the horizon. |
| [B. The state cost of optimal reads in online histogram sampling](preprints/02-state-cost.pdf) | With $K$ letters and $K$ draws, one state per possible histogram of size $K$ suffices through $K+2$ with a free clock. At $K+3$, attaining every read minimum requires $\Theta(K^2)$ additional states for $K\ge 3$. |
| [C. Optimal reads and state bounds for online sample histograms](preprints/read-costs/optimal-reads-and-state-bounds.pdf) | With five letters and five draws one policy attains every read minimum through position 15. The first horizon with positive minimax cumulative read excess lies between 16 and 48 inclusive. With no free clock, exact answers through 15 require at least 756 states, rising to 1,210 if the policy also attains every read minimum. |
| [D. The price of a state limit in exact online sampling](preprints/read-costs/price-of-a-state-limit.pdf) | With five letters, five draws and a free clock through position eight, the minimax cumulative excess is 1/84 at every width from 126 to 133. The least width for zero excess lies in **[162, 179]**. |
| [E. Hidden read probabilities in exact online sampling](preprints/read-costs/private-weights.pdf) | The joint law of the final read-or-skip decision and answer can hide different probabilities in private states. A single possible earlier skip can halve the largest discrepancy compatible with the local table. |
| [F. Open intervals of hidden probabilities in finite stochastic machines](preprints/read-costs/hidden-intervals.pdf) | After five zeros, the probability of skipping both next letters can fit every finite observation depth and still be impossible for any one finite machine at all depths. Exact optimal sampling is required through 15. On a family of longer inputs the response is a prescribed binary signal. |

## The 179-state machine

[Issue #1](https://github.com/r314tive/exact-online-histograms/issues/1) asked for a machine below width 281. Two examples from Paper D are shown alongside the original. All three give exact answers and attain every one-step read minimum. The last column reports the worst cumulative loss in the probability of preparing a read answer in advance, compared with knowing the full past. Smaller is better.

| Machine | States before positions 6, 7 and 8 | Width | Worst cumulative preparation deficit |
| --- | --- | ---: | ---: |
| [Original generator](preprints/supplement/clock/export.py) | 126, 281, 206 | 281 | 2/63 |
| [Smaller machine](preprints/read-costs/state-limit/clock/machine179.json) | 126, 179, 176 | 179 | 17/252 |
| [Preserves the original preparation deficit](preprints/read-costs/state-limit/clock/weighted181.json) | 126, 181, 171 | 181 | 2/63 |

Run the [original checker](preprints/supplement/clock/challenge.py) for the [public format](preprints/supplement/clock/CHALLENGE.md) from the repository root with CPython 3.11 or later.

```sh
python3 -IBS preprints/supplement/clock/challenge.py preprints/read-costs/state-limit/clock/machine179.json
python3 -IBS preprints/supplement/clock/challenge.py preprints/read-costs/state-limit/clock/weighted181.json
```

The first five positions follow a fixed rule. Read each letter and keep the running histogram. Starting from one word per histogram, the checker tests stops at positions six and seven and all 15,750 terminal inputs at position eight. A [second check](preprints/read-costs/check-words.py) visits all 488,280 nonempty words of lengths one through eight for each of the three machines. [Paper D, §§6–8](preprints/read-costs/price-of-a-state-limit.pdf) gives the lower bound and the constructions. The exact minimum width is open.

## Reproduction and citation

| Zenodo collection | Files in this repository |
| --- | --- |
| [A–B · Exact online sample histograms under partial observation](https://doi.org/10.5281/zenodo.25738437) | [Supplement](preprints/supplement/) · [BibTeX](preprints/collection.bib) · [SHA-256](preprints/zenodo-v1.sha256) |
| [C–F · Read costs, memory and hidden probabilities in exact online sampling](https://doi.org/10.5281/zenodo.25758249) | [Verification guide and sources](preprints/read-costs/) · [Rebuild the archives](preprints/read-costs/build-archives.py) · [BibTeX](preprints/read-costs/collection.bib) · [SHA-256](preprints/read-costs/zenodo-v1.sha256) |

For a specific result, cite the collection and give the paper title and section or theorem number. Each collection contains the PDFs and ZIP supplements. The supplements are unpacked here.

Use a fresh checkout or the GitHub source archive. The supplements are verified byte for byte. If Git has already converted files to CRLF, updating an existing checkout may leave those files unchanged. To get a separate copy with the original line endings, run

```sh
git clone -c core.autocrlf=false https://github.com/r314tive/exact-online-histograms.git histogram-replay
cd histogram-replay
```

Run the finite checks from the repository root on a POSIX host with CPython 3.11 or later and its standard library.

```sh
python3 -IBS preprints/supplement/verify.py
(cd preprints/read-costs/horizon15 && python3 -IBS check-math.py)
(cd preprints/read-costs/state-limit && python3 -IBS check.py)
(cd preprints/read-costs/hidden-probabilities && python3 -IBS check-notes.py)
```

The [Lean 4 proof through 15](preprints/read-costs/horizon15/proofs/Through15.lean), [state bounds](preprints/read-costs/horizon15/Bounds/Audit.lean) and [hidden probability results](preprints/read-costs/hidden-probabilities/Bias15.lean) have separate checks. Paper D combines mathematical arguments and exact computations. The [verification guide](preprints/read-costs/) lists the scope of each check.

These are preprints for independent review. In the two collections, papers, documentation and original data use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original software and Lean proofs use the MIT license. See each supplement for its terms.

<details>
<summary>Earlier Lean 4 proof through position 14 · statement and instructions</summary>

[Research note (PDF)](paper/histograms.pdf) · [LaTeX source](paper/histograms.tex) · [Main theorems](proofs/Through14.lean) · [Certificates](certificates)

A stream contains five possible letters. At any fixed stopping position, return the histogram of a uniformly chosen sample of five **positions** without replacement, or all positions if fewer have arrived. Decide whether to read each letter before seeing it or knowing that the stream will stop.

**One policy attains the full-information one-step bound at every decision through position 14.** In particular, the minimum worst-case cumulative excess is $\Delta_{5,5}(14)=0$. This is a result about expected reads. The first five positions must still be read.

For example, suppose the first five letters are all distinct. If the stream stops at six, omitting a uniform position returns the old histogram with probability $2/6$ for each possible incoming letter. The sampler can skip with probability $1/3$. The theorem says that all these locally optimal decisions can coexist in one policy, including after skips.

### The formal statement

The declarations live in `CF6753.Sparse.Horizon`. The endpoint has no hypothesis about an input table or an external checker.

```lean
theorem delta14 : IsLeast (Minimax.achieved (boxLaw 5 5) 14) 0
```

| Declaration | What it asserts |
| --- | --- |
| [simultaneous14](proofs/Through14.lean) | One finite rational policy, one coin per state before the letter and stop signal, exact answers and optimal read and skip masses at every prefix of length below 14. |
| [allFourteen](proofs/Through14.lean) | The minimum is attained for every horizon from 0 to 14. |
| [delta14](proofs/Through14.lean) | The minimum at horizon 14 is zero. |

Inputs and stopping positions are fixed independently of private randomness. The number of private states has no common upper bound across policies. Paper C extends the result to position 15. Efficient implementations, random-bit complexity and adaptive stopping are outside this proof.

### Verification result

On 28 December 2026, Lean 4.19.0 with Mathlib v4.19.0 checked all seven starts on macOS arm64. The run covered 2,111 certificate modules, 271,257 partial rows, 657,902 row checks for symmetry generators and 23,647 orbit representatives. A fresh Lean process imported the assembled proof and checked the types of all three theorems above. Each depends only on `propext`, `Classical.choice` and `Quot.sound`.

The local build checked the witnesses in batches. We compared the expanded certificate sources with the seven published archives. The common modules also passed a clean build. A second full run from a fresh clone has not been performed.

### Check the proofs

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

### How the proof fits together

1. [Law](CF6753/Law.lean) defines the uniform distribution on subsets of positions. [Model](CF6753/Model.lean), [Protocol](CF6753/Protocol.lean) and [Minimax](CF6753/Minimax.lean) define legal policies and the objective. For each answer the largest possible skipped mass is the minimum over incoming letters.
2. [Decoder](Sparse/Decoder.lean) reconstructs the fully informed row from the remaining answer and destination masses. Partial rows cannot inspect the true context. [Lift](Sparse/Lift.lean) proves conservation and connects the data to [the policy checker](CF6753/Checker.lean).
3. [OrbitFrame](Sparse/OrbitFrame.lean) and [Auto](Sparse/Auto.lean) transport the checks from representatives using verified simultaneous permutations. The proof covers 271,257 partial rows, 23,647 representatives and 34,745 outgoing edges of nonterminal representatives.
4. [Range](Sparse/Range.lean) joins checked intervals. [Attainment](proofs/Attainment.lean) assembles a common policy for all stopping positions. [Through14](proofs/Through14.lean) discharges every case.

The local finite checks are sufficient conditions. A rejected encoding does not imply a lower bound. The proof establishes existence of a policy from the Lean data. No claim is made that the representation is minimal or that every policy admits this compression.

To rebuild the paper, run `cd paper && tectonic histograms.tex`. AI assistance was used in the proof development, tests and manuscript. The note is shared for independent review.

</details>
