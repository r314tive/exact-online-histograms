# Hidden probabilities in exact online sampling

**Ilmar Yunusov** · [ORCID](https://orcid.org/0009-0007-7851-8036) · 29 December 2026

This supplement accompanies two manuscripts.

* [Hidden read probabilities in exact online sampling](note/private-weights.tex) studies the gap between a terminal observation and a weight stored in a private state. It also analyzes the compression of seven witnesses.
* [Open intervals of hidden probabilities in finite stochastic machines](note/hidden-intervals.tex) gives examples where a value fits every finite set of observations but no one finite machine realizes it at all depths.

The sampling task has five letters and sample size five. On a fixed word the policy decides whether to read before learning the current letter or the signal to stop. On every nonempty prefix the answer must have the histogram law of a uniform sample of positions. After step fifteen the second paper adds a specified binary observation. The late observation is an extra hypothesis for its state bounds. It gives no obstruction to exact sampling at step sixteen.

## What to check first

Extract into an empty directory and run from its root. Keep logs outside that directory. Use Bash, a UTF-8 locale and CPython 3.11 or later on a POSIX host with the standard library, including `lzma` and `resource`. No solver, database, external witnesses or credentials are required.

```sh
python3 -IBS check-files.py
python3 -IBS check-notes.py
```

The first command checks the input inventory and SHA-256 digests. It ignores logs with the `.log` suffix, `.DS_Store` and the top-level working directories listed in `check-files.py`. The second recomputes finite calculations for the manuscripts. It checks positional sampling, the maximum and the two slopes, table totals from the supplied signature counts, exact controller tests for indices zero through four, determinants, event margins, the ordered early test inputs and deterministic generation of the middle tests. Look for `PASS manuscript calculations and finite controller tests`. These tests give examples and numerical checks. The universal arguments are in the manuscripts and the Lean files indicated below.

For a separate exact rank calculation with a C11 compiler available as `cc`, run

```sh
python3 -IBS tests/notes/early.py
```

It certifies both sides of six rank calculations by modular elimination and integer verification of independent null vectors. The total through past length nine is 1,210. The Lean lower bound uses a different triangular test.

## Data and the orbit census

The seven `.d15v3` files total 74,624,644 bytes. They decode to 4,179,673,922 bytes with 58,170,602 rational entries. See [FORMAT.md](FORMAT.md) for all layers. File sizes and coverage counts concern this specific collection. The transport is not a minimality theorem. Check the digest of each entire file before use.

```sh
python3 -IBS codec/unmix.py
python3 -IBS codec/audit_new.py
python3 -IBS codec/squares.py
python3 -IBS check-compression.py
```

These commands stream the arrays, recompute the stabilizers and support statistics in `codec/counts`, classify the squarefree blocks, and decode and re-encode all intermediate frames. They can take several minutes each. No four-gigabyte extraction is needed. The last check distinguishes equality of uncompressed columns from reproduction of compressed bytes. XZ output can depend on the library. For byte comparison to older gzip inputs or a strict reconstruction of the earlier Q2 files, see [FORMAT.md](FORMAT.md). The older residual stream is an internal step of `codec/repack.py`. The command-line interface of `convert/verify_fold.py` takes an external directory of D15F1 files. Use `codec/unmix.py` as the decoder of the shipped files.

## Lean setup

Use Git, curl, tar, gzip, Elan and Lake. The pinned toolchain is Lean 4.19.0. The supplied manifest selects Mathlib v4.19.0 at `c44e0c8ee63ca166450922a373c7409c5d26b00b` and its transitive dependencies. Keep it unchanged. To fetch the required imports on a networked machine run

```sh
bash dependencies.sh
```

The local validation used native macOS arm64 with previously populated dependencies through Lake package overrides. A clean network download was outside that validation. The archive has no third-party caches or prebuilt proof objects.

## Proof checks

Use a fresh extraction for each `check.sh` run. The two commands below are alternatives. The shorter one checks the first start, the local theorems and the 75 capacity comparisons on that witness. It does not prove the joint result on all starts.

```sh
JOBS=2 lake env bash check.sh --smoke
```

```sh
JOBS=4 CHECK_CONCRETE=1 lake env bash check.sh
```

The second command includes an additional direct expansion with a C++17 compiler supporting unsigned 128-bit integers, zlib development files and `getrusage`. Omit `CHECK_CONCRETE=1` to run the Lean replay without the expansion. For just the independent expansion, `python3 -IBS tools/concrete.py` in a clean tree checks every context and transfer. It counts 42,628,815 indices in one explicit implementation. The Lean existence theorem does not assert that storage size. An index excludes tables, sampling work and random bits.

For the conditional state bounds run the following separately. This check creates `bound-build/` and can share an extraction with one of the two commands above.

```sh
JOBS=2 lake env bash check-levels.sh
```

The script rebuilds the early test from pivots, checks its source digest, verifies the 1,210-row triangle in 32 intervals, rebuilds the five middle levels and checks the conditional endpoints. A full replay takes hours and substantial RAM. The local validation host had 48 GiB. A minimum has not been determined. Lower `JOBS` on smaller hosts. Interrupted runs do not resume.

| Run | Last successful marker |
| --- | --- |
| First start | `PASS smoke only certificate modules 165` |
| All starts | `PASS all seven and final endpoints certificate modules 10526` |
| Conditional bounds | `PASS level theorem audit 24` |
| Concrete expansion alone | `PASS all seven concrete expansions` |

Require exit status zero as well as the marker. Never use a partial log to infer a completed run.

## Map of the proofs

| Assertion | Main Lean entry points |
| --- | --- |
| One policy attains every read minimum through fifteen, including zero minimax excess | `proofs/Through15.lean`, `simultaneous15`, `allFifteen`, `delta15` and `FinalAudit.lean` |
| Observable row law and rank, private mixtures and insertion | `ObservableLaw`, `TwoRows`, `ObservedSplit`, `Overlap` |
| Local orbit conditions and sharp gaps | `OrbitCost` |
| Exact price and discrepancy ranges | `PrivateCoin`, `Excess`, `Peak`, `region15` in file `Bias15.lean` |
| Two hidden skips, including the sharper shared-mass bound | `PairTrace`, `ShadowRange`, `LayerIn`, `exact_triple` in `Bias15.lean` |
| All depths, possible open endpoints and the two quantifier orders | `spectrum15`, `open_top15`, `open_bottom15` in `Bias15.lean` |
| Rational inequalities behind the logarithmic order | `GridGap`, `LowerGap`, `Phase`, `FinitePhase`, `FullSpectrum`, `StateTrade` |
| The 2,058 and 2,060 plus delay bounds under the required observation | `first_contact` and `first_endpoint` in file `FirstCost.lean` |

File names in this map describe where to look. Most results are in `CF6753`. The general table results use `OrbitCost` and `TwoRows`. See `LocalAudit.lean` and `LevelsAudit.lean` for the actual names and dependency checks. The smaller controller counts, the 2,078 and 2,079 refinements, the bound of depth plus 2,069, and the changes of observation are additional mathematical arguments. The logarithmic order follows from the finite rational inequalities. Census counts and byte comparisons are computations on the supplied data.

## Verification boundary

The checker builds the common modules and local extensions, then generates typed Lean declarations from the recovered data. Before elaboration, every decompressed case source must match its SHA-256 digest in `reference/`. The hashes identify the files. Mathematical validity comes from the kernel. A manifest inside an archive does not authenticate its publisher.

`Replay.lean` runs the elaborator at trust level zero. It groups sources with equal imports and gives each file the transitive closure of those imports. Siblings are unavailable during a batch. Generated declarations stay in memory and later modules import the checked results. Repeated diagnostic print commands are removed. The driver checks the registered theorems and their dependencies. Ordinary Lean and Mathlib imports are trusted. The runtime initialization uses Lean's unsafe facilities separately from the proof terms. The proofs use no `sorry` or `native_decide`. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

Negative controls include an invalid interval proof, altered targets, unavailable responses, noncanonical orbit data and damaged frames. The data checks and the kernel checks answer different questions. A replay verifies the supplied witnesses and does not rerun their search.

The sources use the AMS classes, booktabs, xcolor and hyperref. The PDFs were typeset with Tectonic 0.17.0 and `SOURCE_DATE_EPOCH=1798502400`. The [earlier two-paper collection](https://doi.org/10.5281/zenodo.25738437) introduces the sampling problem and the free-clock model. Its files are independent of this supplement.

The manuscripts, documentation and original data use CC BY 4.0. Original code and Lean proofs use MIT. See [RIGHTS.md](RIGHTS.md) and [MIT.txt](MIT.txt).
