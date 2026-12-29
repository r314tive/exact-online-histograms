# Optimal reads and state bounds for online sample histograms

Ilmar Yunusov • 29 December 2026

This supplement includes the manuscript source, seven exact witnesses,
Lean source and the programs for the finite calculations. `CF6753` is
an internal namespace. No database or server is needed.

## Results and entry points

The alphabet and sample size both equal five. A decision to read precedes access
to the letter and the signal that the stream ends. Inputs and stopping times
are fixed independently of the private randomness. All state bounds concern
legal finite rational policies that answer exactly at every possible stop
through the stated horizon. The clock counts as state.

| Conclusion | Where to check it |
| --- | --- |
| One exact finite rational policy attains minimum read probabilities at every prefix through 15 | `proofs/Through15.lean`, `simultaneous15` |
| Zero is an attained minimum at each horizon through 15 | `allFifteen` and `delta15`, with the original objective in `FinalAudit.lean` |
| Exact answers require at least 756 states at each of 14 and 15 | `Bounds/StateCount.lean`, `states14` and `states15` |
| Zero worst excess requires at least 1,065 states at 14 and 1,210 at 15 | Generated `Bounds.Tight14` and `Bounds.Tight15`, endpoint types in `Bounds/Audit.lean` |

The lower bounds do not determine the minimum stochastic state count. The width with a free clock, general rank
formula, signed realizations, quantitative excess bounds and the obstruction
at 48 use mathematical arguments outside Lean. `check-math.py` checks the
accompanying finite calculations. The first positive horizon lies between 16 and 48
inclusive. At 48 the bound is greater than 3.7888 × 10⁻¹⁰. Its finite
checks use the tables in `Bounds/prices-48.txt` and `Bounds/cover-48.txt`.

## Short checks

Extract the archive into an empty directory. Run each command from the top of
the extracted tree. Keep the inputs unchanged and save logs outside it.
Use CPython 3.11 or later with the standard library, including `lzma`. Run the tools in a UTF-8
locale.
No optimization solver is needed. The archive reproduces verification
from the supplied witnesses, pivot lists and prices. It does not rerun
the searches that found them.

```sh
python3 -IBS check-math.py
```

This checks the supplied inventory, recomputes the numbers of physical and
representative states, checks the 756-row triangle, derives the ranks by
two methods and verifies the finite inequalities for the two excess results.
Look for `PASS all accompanying finite calculations`.
For an independent check of the seven data streams use the following command.
The four gigabytes of uncompressed arrays are not written to disk.

```sh
python3 -IBS convert/verify_fold.py
```

## Lean setup

Use Bash, gzip, Git, curl, tar and Lean with Lake. The toolchain file selects Lean
4.19.0. The manifest selects Mathlib v4.19.0 at
`c44e0c8ee63ca166450922a373c7409c5d26b00b` and its transitive dependencies.
Keep the supplied manifest. On a networked machine with Elan, fetch the
specific Mathlib imports and their dependencies.

```sh
bash dependencies.sh
```

The local validation used native macOS arm64 with previously populated
Mathlib and dependency caches supplied to Lake by local package overrides.
An online download into a new account was outside that validation.
The archive includes no prebuilt proof objects or third-party caches.
After setup the package uses no remote solver or data service.

## Two independent Lean runs

Use a fresh extraction for each run of `check.sh`. Its smoke mode and
full mode create the same local build directories. The two commands below
are alternatives. A smoke run does not establish a theorem about all seven
starts.

```sh
JOBS=2 lake env bash check.sh --smoke
```

```sh
JOBS=4 CHECK_CONCRETE=1 lake env bash check.sh
```

The full command also checks the direct expansion with a separate C++17
program. For that option use a compiler with unsigned 128-bit integers
and zlib development files on a POSIX host with `getrusage`. To run Lean alone omit `CHECK_CONCRETE=1`. For
the concrete expansion alone use `python3 -IBS tools/concrete.py` in a clean
tree. It checks the laws for every concrete context and every transfer and
counts 42,628,815 indices. A 26-bit index does not include transition tables,
sampling work or random bits. The policy type used in Lean retains extra
information and the existence theorem does not assert this implementation size.

The state lower bounds use `bound-build/` and can run in the same extraction
as either mode above. Use a fresh copy for a repeated state check.

```sh
JOBS=2 lake env bash check-bounds.sh
```

The lower-bound run reconstructs two integer systems from their pivot lists,
checks the generated source hashes and proves a triangle in 32 intervals
for each system. It also checks the ordinary state bounds. A full run
requires many hours and substantial RAM. The validation host had 48 GiB.
A minimum RAM requirement has not been established. On a smaller host
reduce `JOBS`. The scripts do not resume interrupted runs.

| Mode | Required end of successful output |
| --- | --- |
| Smoke | `PASS smoke only certificate modules 165` |
| All starts | `PASS all seven and final endpoints certificate modules 10526` |
| State bounds | `PASS four state bounds, 64 checked intervals and standard axiom reports` |
| Concrete only | `PASS all seven concrete expansions` |

Require exit status zero in addition to the displayed markers. To compile
the typesetting source use a LaTeX distribution with AMS classes, booktabs,
xcolor and hyperref. The PDF was typeset with Tectonic.

## What the proof check does

The checks first rebuild 54 common modules. For each start, the converter
recovers the exact JSON records and emits tables and changes of frame.
`splitcheck.py` generates typed declarations. Each decompressed source
must match its SHA-256 reference in `reference/` before elaboration.
The hash binds a particular artifact. Validity comes from kernel checking.
The inventory detects changes relative to this copy and cannot authenticate
its publisher.

`Replay.lean` runs the Lean elaborator at trust level zero. It reads generated
modules in batches with equal imports. Each file sees the transitive closure
of its imports. Sibling declarations are unavailable while the batch is checked.
The driver keeps generated module data in memory and removes repeated diagnostic
print commands. It checks the registered result theorems and their actual
dependencies. Each generated module is checked from source once per run. Later modules
import those checked declarations from memory. No previously built generated
`.olean` files are used.
Ordinary Lean and Mathlib imports are part of the trust base. The driver's
initializer uses Lean's unsafe runtime facilities. Those facilities are
separate from the proof terms. The endpoints require only `propext`,
`Classical.choice` and `Quot.sound`. No proof uses `sorry` or `native_decide`.

Tests cover malformed witnesses, noncommuting frames, omitted carry checks,
an invalid interval proof and wrong targets that preserve total mass.
The full runs are separate from the numerical checks. The latter cannot
substitute for either proof.

The companion [two-paper collection](https://doi.org/10.5281/zenodo.25738437)
introduces the read problem and the public-clock model. Its supplementary
files are independent of this archive. The present paper and Lean project
are separate from that release.

See [FORMAT.md](FORMAT.md) for the representation and size comparison.
The manuscript, documentation and original data use CC BY 4.0. Original
code and Lean proofs use MIT. See [RIGHTS.md](RIGHTS.md) and [MIT.txt](MIT.txt).
