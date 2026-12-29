# Read costs, memory and hidden probabilities in exact online sampling

[Ilmar Yunusov](https://orcid.org/0009-0007-7851-8036) · [Zenodo v1.0](https://doi.org/10.5281/zenodo.25758249) · [BibTeX](collection.bib) · [SHA-256 for the seven Zenodo files](zenodo-v1.sha256)

| Paper | Source | Supplement |
| --- | --- | --- |
| [C. Optimal reads and state bounds for online sample histograms](optimal-reads-and-state-bounds.pdf) | [LaTeX](horizon15/paper/exact-online-histograms-15.tex) | [Seven witnesses and state bounds](horizon15/) |
| [D. The price of a state limit in exact online sampling](price-of-a-state-limit.pdf) | [LaTeX](state-limit/paper/price-of-a-state-limit.tex) | [Five machines, exact verifiers and lower bounds](state-limit/) |
| [E. Hidden read probabilities in exact online sampling](private-weights.pdf) | [LaTeX](hidden-probabilities/note/private-weights.tex) | [Observation laws and compact witnesses](hidden-probabilities/) |
| [F. Open intervals of hidden probabilities in finite stochastic machines](hidden-intervals.pdf) | [LaTeX](hidden-probabilities/note/hidden-intervals.tex) | [Interval constructions and state bounds](hidden-probabilities/) |

The three folders contain the unpacked supplements. Each has an inventory named `SHA256SUMS`. To check the distribution, put the four PDFs and three ZIPs together with [zenodo-v1.sha256](zenodo-v1.sha256) in one directory and run `shasum -a 256 -c zenodo-v1.sha256` there.

## Rebuild the archives

The repository includes [a script](build-archives.py) that recreates all three ZIPs from the listed members and verifies the SHA-256 digests of all seven files. Use CPython 3.11 or later and a fresh checkout with the original LF line endings. The [Git attributes](../.gitattributes) preserve the bytes under `preprints/`. If an earlier checkout converted files to CRLF, use a fresh clone or the GitHub source archive.

Run the commands from this directory. The script holds the 167,836,191 output bytes in memory plus working buffers. The first command checks the files in memory. The second also writes them to a new directory next to the repository.

```sh
python3 -IBS build-archives.py
python3 -IBS build-archives.py ../../../read-costs-v1
```

CPython 3.11.14, 3.12.13 and 3.14.4 reproduced all seven files byte for byte with zlib 1.2.12. Other versions of zlib may produce different compressed bytes. The inventories let you compare individual members even if the ZIP digests differ. The script ignores files outside the inventories.

## Start with the machines

Run these commands from `preprints/read-costs/` on a POSIX host with a UTF-8 locale and CPython 3.11 or later. Use the standard library with `lzma` and `resource` available. Keep logs outside the supplement folders.

```sh
python3 -IBS ../supplement/clock/challenge.py state-limit/clock/machine179.json
(cd state-limit && python3 -IBS check.py)
```

The first command uses the checker from [the original problem](https://github.com/r314tive/exact-online-histograms/issues/1). A download of D alone includes the same checker at `clock/challenge.py`. The second command regenerates the five machines, checks them forwards and backwards, and repeats the finite lower-bound calculations. Look for `PASS complete supplement`. The mathematical reductions are in D.

The five generators in [D](state-limit/README.md) write the final LF as a byte so that a text stream configured for CRLF leaves the JSON unchanged. The byte comparison remains strict. We tested this case by configuring child processes for CRLF output on macOS. A native Windows replay has yet to be verified.

The repository includes a separate [check on ordered words](check-words.py). Run it from this directory with the earlier collection in place.

```sh
python3 -IBS check-words.py
```

For each of the three machines in the main README, this visits all 488,280 nonempty words of lengths one through eight, including all 390,625 words of length eight. The first five steps read every letter and retain the running histogram. The check builds the target laws by counting subsets with and without each newly arrived position. It verifies the answer laws, the minimum read probabilities and the number of reachable states in each layer. Use the original checker for the preparation deficit.

## Finite calculations for C, E and F

```sh
(cd horizon15 && python3 -IBS check-math.py)
(cd hidden-probabilities && python3 -IBS check-files.py && python3 -IBS check-notes.py)
```

The success markers are `PASS all accompanying finite calculations` and `PASS manuscript calculations and finite controller tests`. The two supplements use different encodings of the same seven witnesses. The 58,170,602 entries occupy 90,247,279 bytes in C and 74,624,644 bytes in E–F. These sizes count the seven encoded data files in each supplement. See [the compact format](hidden-probabilities/FORMAT.md) for what is stored.

The repository also includes a [stream comparison](compare-witnesses.py). Run it from this directory with both supplements in place.

```sh
python3 -IBS compare-witnesses.py
```

It compares the decoded arrays byte for byte without writing the expanded JSON to disk. Expect `PASS seven identical streams, 58170602 entries, 4179673922 bytes`. The two decoders share the residual calculation. Matching streams establish agreement for these witnesses. The Lean checks below establish the stated sampling results.

## Lean proofs

Start from clean supplement folders. The C and E–F supplements are separate Lake projects pinned to Lean 4.19.0 and Mathlib v4.19.0. Use the [C instructions](horizon15/README.md) and [E–F instructions](hidden-probabilities/README.md) for prerequisites and lower-cost checks. The full commands below include an independent C++17 expansion. Run the blocks one at a time. Each full replay takes hours and substantial memory.

```sh
(
  set -e
  cd horizon15
  bash dependencies.sh
  JOBS=4 CHECK_CONCRETE=1 lake env bash check.sh
  JOBS=2 lake env bash check-bounds.sh
)
```

```sh
(
  set -e
  cd hidden-probabilities
  bash dependencies.sh
  JOBS=4 CHECK_CONCRETE=1 lake env bash check.sh
  JOBS=2 lake env bash check-levels.sh
)
```

Require exit status zero and the corresponding final markers.

| Check | Expected output |
| --- | --- |
| Each full replay | `PASS all seven and final endpoints certificate modules 10526` |
| State lower bounds in C | `PASS four state bounds, 64 checked intervals and standard axiom reports` |
| Conditional bounds in F | `PASS level theorem audit 24` |

The [C endpoint](horizon15/FinalAudit.lean) gives one rational policy that attains the read minima through 15. The obstruction at 48 uses a mathematical argument and finite calculations. The [E–F proof map](hidden-probabilities/README.md#map-of-the-proofs) separates the interval theorems and finite inequalities from the sharper controller counts and state bounds proved in the text. F imposes a binary observation on a family of longer inputs. For five letters and five draws, whether a single exact sampler attains all read minima through position 16 remains open.

## Verification scope

Local checks used native macOS 26.6.2 on Apple silicon, CPython 3.14.4, Lean 4.19.0 and Mathlib v4.19.0 with cached dependencies and Lake package overrides. A clean network installation was outside the checks. The host had 48 GiB of memory. The minimum memory requirement is unknown.

Each full replay checked all 10,526 certificate modules across seven initial histograms up to relabeling, with the C++ expansion enabled. The two encodings produced the same certificate sources. Both checks reached the theorems for position 15. The E–F replay also audited the axiom dependencies of 15 theorems in [Bias15.lean](hidden-probabilities/Bias15.lean).

The state bounds in C used 64 checked intervals, 32 each for positions 14 and 15. The E–F check reused the argument for 15, checked those 32 intervals again and audited the axiom dependencies of 24 named results. The finite calculations for C–F, the ordered-word check and the stream comparison also passed with CPython 3.11.14.

All four PDFs were reproduced byte for byte with Tectonic 0.17.0 from the LaTeX files above. With the same cached typesetting resources, use `SOURCE_DATE_EPOCH=1798521774` for C and `SOURCE_DATE_EPOCH=1798502400` for D, E and F. C's source produces `exact-online-histograms-15.pdf`, distributed here as `optimal-reads-and-state-bounds.pdf`.

The papers, typesetting sources, documentation and original data use CC BY 4.0. Original code and Lean proofs use MIT. See the terms for [C](horizon15/RIGHTS.md), [D](state-limit/RIGHTS.md) and [E–F](hidden-probabilities/RIGHTS.md).
