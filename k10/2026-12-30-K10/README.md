# How many distance strings encode one word?

**30 December 2026**

[Five-page paper](distance-words.pdf) · [Interactive example](references.html) · [Formal source](References.lean) · [Подробно по-русски](README.ru.md)

Research appendix K10. Draft for review. This work postdates the [archived study](https://doi.org/10.5281/zenodo.25758249). It concerns the storage of offline certificates. The sampling policy remains fixed.

## Read the result

A zero introduces a label. A positive integer copies the label at that distance in the past. Both `0 1 1` and `0 1 2` describe the same word of three equal labels and use three bytes. Requiring each pointer to target the latest occurrence selects the former.

Suppose the labels and column boundaries are given. For unrestricted targets each block of size `m` contributes `(m−1)!` choices. If the original is **guaranteed to attain minimum byte length**, each repeat contributes the number of earlier matching positions within the byte width of its nearest distance. The value of the minimum itself is computable from the labels. Across our 37 columns a joint fixed-length index for all choices needs 30,907,898 bits in the unrestricted case, 17,643,450 under the minimum promise, and zero given the nearest rule. These counts exclude the labels themselves. They give no unconditional bound for file compression.

On the seven inputs, changing just the fifth field and keeping an XZ prefix only on strict improvement saves 2,474,450 bytes after headers. K10V uses 72,150,194 bytes, K10U 70,456,056 and K10J 70,453,655. The latter two use different representations for the remaining payload. This kit carries **K10U** and the 1,263,329 bytes needed to reconstruct the rest of the original E/F archive. The [ledger](three-families.log) gives all 21 comparisons. See also the [case counts](factorials.log), [shortest counts](minimum.log), [replay record](recover.log) and [boundary tests](checks.log).

## Run locally

From the directory containing this file, use CPython 3.11 or later with `lzma` and `zlib` and assertions enabled. Keep the separately supplied SHA-256 for the outer ZIP. Use these commands only with the designated corpus. Each command below can run independently.

```sh
python3 -IBS verify.py
python3 -IBS k10.py --check
python3 -IBS verify.py --replay
python3 -IBS k10.py --restore ../private-weights-lean.zip
```

1. Check the [file list](SHA256SUMS), stored proof reports, source identities and packet digests.
2. Recover the 75,887,973 bytes of the original ZIP in memory and verify all 214 entries.
3. Repeat recovery, negative tests, enumeration and corpus counts and compare with the stored logs.
4. Save the original ZIP under an unused name. Its SHA-256 is `85f66e3e25d60d1b2b7026c3778345ad1e42c5daebd85fdaef629ce6b827ff9b`.

The 22 changed prefixes require an XZ encoder that regenerates the exact bytes. CPython 3.11.14 with liblzma 5.4.3 and CPython 3.14.4 with liblzma 5.8.3 both worked on macOS arm64. Other versions may differ. The code checks output identities and rejects mismatches. Keep the original ZIP or the U8 fallback for long-term preservation.

For direct comparison, supply the published E/F archive. The optional J9 source lives in the separate private G–I kit. The last two commands write to fresh directories.

```sh
python3 -IBS verify.py --original ../private-weights-lean.zip
python3 -IBS verify.py --j9 ../2026-12-29-CDEF/bits/j9
python3 -IBS reproduce.py --compare ../CF6753-K10-offline.zip
python3 -IBS k10.py --j9 ../2026-12-29-CDEF/bits/j9 --save ../new-k10j
python3 -IBS k10.py --unpack-j9 ../new-k10j --save ../new-j9
```

## Proof boundary

The [87 theorem reports](proof.log) cover a partial bijection on canonically serialized columns up to 710,000 tokens, the exact number of spellings, and fixed-width embedding criteria. The cost theorem works for any nondecreasing local cost. The general coefficient formula, executable ranking, counts on files, Python, XZ and ZIP remain outside Lean. Replaying a receipt alone cannot establish theorems.

To re-elaborate [References.lean](References.lean) from source, point the command at an existing Mathlib environment as specified inside E/F. Use Lean 4.19.0 at `6caaee842e94` and Mathlib v4.19.0 at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The script checks the Lean build and imported module availability. Check the Mathlib revision through the E/F instructions.

```sh
kit="$PWD"
(cd ../ef-environment && unset LEAN_PATH LEAN_SRC_PATH && lake env python3 -IBS "$kit/check_lean.py")
```

For the sampling theorem itself use the instructions **inside** E/F or C. To rebuild the [paper](distance-words.tex) with cached Tectonic 0.17.0 resources and ReportLab 4.4.10 use `python3 -IB typeset.py ../typeset-K10`. Use a fresh output directory for the paper.

[Rights](RIGHTS.md) · [MIT software license](MIT.txt)

