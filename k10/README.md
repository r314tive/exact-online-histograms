# A reading copy of the K10 appendix

**30 December 2026** · [Русская инструкция](START.ru.md)

[Read the paper](2026-12-30-K10/distance-words.pdf) · [Try an example](2026-12-30-K10/references.html) · [Inspect the Lean proof](2026-12-30-K10/References.lean)

This draft supplement postdates [papers E and F](https://doi.org/10.5281/zenodo.25758249). It includes all 57 files of the complete edition outside `ku/`. The 87 theorems can be checked in the pinned Mathlib environment without the eight omitted data files.

## Directory layout

Check the archive digests before running any scripts. Unpack the two ZIP files side by side. Start all commands on this page in **CF6753-K10-review** next to this file. Avoid an extra directory level if the extraction tool offers to add one.

```text
CF6753-Research-20261229/
    2026-12-29-CDEF/
        EF/upload/private-weights-lean.zip
        bits/j9/
CF6753-K10-review/
    START.ru.md
    supplement.py
    2026-12-30-K10/
        References.lean
        verify.py
```

The [full guide](2026-12-30-K10/README.md) inside the kit assumes a standalone installation. From inside `2026-12-30-K10` the companion directory in this layout is `../../CF6753-Research-20261229` and the ZIP saved below is `../../CF6753-K10-offline.zip`. The commands on this page let you stay at the top level of the reading copy instead.

## Verify the reading copy

Use CPython 3.11+ with `lzma` and `zlib` and assertions enabled. The first command works without the companion archive or Lean.

```sh
python3 -IBS supplement.py
```

To add the missing data from the published E/F ZIP, run the next command. It needs about 72 MB of free space. You may substitute a path to your copy of the original `private-weights-lean.zip`. An existing `ku/` directory is left intact. Repeat the first command to check a completed kit.

```sh
python3 -IBS supplement.py --add-from-ef ../CF6753-Research-20261229/2026-12-29-CDEF/EF/upload/private-weights-lean.zip
```

This step reproduces the full K10 ZIP in memory. Regenerating the data requires an XZ encoder compatible with the original streams. Both liblzma 5.4.3 and 5.8.3 worked on macOS arm64. Byte-identical outer packaging also depends on the DEFLATE implementation.

## Optional comparisons from the same directory

To save and compare the offline ZIP, use a fresh name and allow another 72 MB.

```sh
python3 -IBS 2026-12-30-K10/reproduce.py --save ../CF6753-K10-offline.zip &&
python3 -IBS 2026-12-30-K10/reproduce.py --compare ../CF6753-K10-offline.zip
```

To repeat all counts and negative tests, compare directly with E/F and round-trip all seven J9 files, run

```sh
(
  set -eu
  src=../CF6753-Research-20261229/2026-12-29-CDEF
  python3 -IBS 2026-12-30-K10/verify.py --original "$src/EF/upload/private-weights-lean.zip" --j9 "$src/bits/j9"
)
```

To keep the seven K10J packets in a new directory and compare the restored J9 files, allow another 71 MB.

```sh
(
  set -eu
  src=../CF6753-Research-20261229/2026-12-29-CDEF/bits/j9
  python3 -IBS 2026-12-30-K10/k10.py --j9 "$src" --save ../new-k10j
  python3 -IBS 2026-12-30-K10/k10.py --unpack-j9 ../new-k10j --data "$src"
)
```

## Check the column theorems

Prepare the E/F project following `CF6753-Research-20261229/2026-12-29-CDEF/joint/README.ru.md`. Return to `CF6753-K10-review` and run

```sh
(
  set -eu
  kit="$PWD/2026-12-30-K10"
  cd ../CF6753-Research-20261229/ef-environment
  unset LEAN_PATH LEAN_SRC_PATH
  lake env python3 -IBS "$kit/check_lean.py"
)
```

Adjust the `cd` argument if the prepared project is elsewhere. The 87 theorems concern reference columns. Use the instructions inside the E/F or C archive for the sampling theorem itself.

[Rights](2026-12-30-K10/RIGHTS.md) · [Software license](2026-12-30-K10/MIT.txt)

## Additional counterexample checks

The [ten separate claims](Regression.lean), [driver](regression.py) and [receipt](regression.log) are exclusive to this reading copy. They test consequences of the frozen source. They are separate from the 87 original K10 theorem reports.

For a canonical word of at most 710,000 labels, conversion accepts all valid spellings exactly when no label occurs more than twice. Restricted to shortest spellings, it accepts all of them exactly when there is just one. The example `0 1 1` and `0 1 2` proves that no function of the labels and byte length can recover every shortest original. The nearest rule distinguishes the two.

Using the same prepared environment, run

```sh
(
  set -eu
  folder="$PWD"
  cd ../CF6753-Research-20261229/ef-environment
  unset LEAN_PATH LEAN_SRC_PATH
  lake env python3 -IBS "$folder/regression.py"
)
```

The driver appends the test source to a disposable copy of the original. It also checks that the inspector accepts a true theorem and rejects a missing name, a definition in place of a theorem, an additional axiom, a placeholder proof and a false equality. These controls cover the inspector. They establish no facts about XZ or the measured data for 37 columns.
