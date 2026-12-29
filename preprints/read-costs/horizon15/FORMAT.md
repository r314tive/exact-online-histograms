# D15F1 witness representation

The format describes seven fixed rational witnesses. It preserves the
uncompressed JSON arrays, including their order and the spelling of each
fraction. Gzip headers and compressed byte choices are outside that promise.
All sizes below count file bytes, without file-system allocation overhead.
Only the final representation is needed for the supplement.

| Representation | Bytes for all seven inputs |
| --- | ---: |
| Canonical JSON | 4,179,673,922 |
| Original compressed JSON | 520,036,476 |
| First integer encoding | 160,818,059 |
| Quotients and remainders with XZ | 126,486,476 |
| D15F1 with derived residuals | 90,247,279 |

| Start | Records | Derived weights | D15F1 bytes |
| --- | ---: | ---: | ---: |
| 50000 | 145,473 | 15,248 | 327,281 |
| 41000 | 2,457,549 | 228,904 | 4,674,367 |
| 32000 | 9,424,593 | 782,703 | 14,273,270 |
| 31100 | 15,505,271 | 1,275,365 | 23,304,023 |
| 22100 | 16,911,899 | 1,353,199 | 25,206,202 |
| 21110 | 12,906,133 | 1,009,707 | 20,548,939 |
| 11111 | 819,684 | 60,981 | 1,913,197 |
| **Total** | **58,170,602** | **4,726,107** | **90,247,279** |

## Framing and columns

Each file starts with three newline-terminated ASCII strings. They are
`D15F1`, the five-digit start and a positive scale `R`. Each frame has a
signed decimal byte count followed by a newline and that many bytes in
absolute value. A negative count tells the partial-row pass it can skip the
frame. A zero line terminates the stream. There is no trailing data.

An XZ frame decompresses to a record count from 1 to 1,000,000, four
length-prefixed byte columns and a weight area. Unsigned variable-length
integers store seven bits per byte, low group first, with bit seven set
when another byte follows. Counts, byte lengths and integer column entries
use this convention.

The columns hold common prefix lengths, suffix lengths, concatenated suffix
bytes and backward row distances for weights. Within a frame the previous
key starts empty. A key consists of a prefix of that key plus the indicated
suffix. The key starts with the opening bracket of the record and ends just
before the closing bracket of its first element. To recover the record append
`],"`, the reduced fraction, and `"]`. Join the records with commas and
surround the result with `[` and `]` without whitespace or a final newline.
A positive distance copies the weight from the row that many places
back. Zero consumes a new weight. Both kinds of reference reset at the
start of the frame.

A raw fraction `p/q` represents probability mass `p/(72072 q)` in a
normalized table. With `q` dividing `10^12 R` put `v = p 10^12 R / q`.
Two unsigned integers are its quotient and remainder on division by `R`.
All quotients come first, followed by all remainders. Each column contains
eight byte planes, starting with the low bytes of all values. The fraction
is recovered by reduction of `v/(10^12 R)`. Zero marks a derived entry.
The stored reference arrays contain positive weights only.

## Which weights are determined

The decoder retains all keys. For an ordered-tail skip from a fully informed
context, the prescribed common answer mass determines the remaining weight.
The decoder first expands the partial skip entries under permutations fixing
the initial histogram. Equal descriptions must agree. On a second pass it
fills each marked entry separately. It enumerates retained subhistograms of
the unordered block, multiplying the corresponding binomial coefficients,
and masks of the ordered continuation. The contribution from partial
contexts is subtracted from the common mass in units of `U = 72072 · 10^12 R`.
There are at most 511 partial copies at these levels. Each weight is bounded
by `U < 2^108`, so summing into separate 128-bit lanes cannot carry. This
is a distribution-time calculation. The mathematical checks on decoded
data are separate.

## Reproduction

The file `convert/reference.json` specifies the scale, the two byte lengths
and SHA-256 digests, the record count and the number of derived entries
for every start. `convert/verify_fold.py` checks all of them. A small
round trip can be made from a clean extraction.

```sh
set -e
mkdir -p concrete-build/example
python3 -IBS convert/verify_fold.py --stdout block-50000-10-1-7.d15f > concrete-build/example/witness.json
python3 -IBS tools/pack.py 50000 concrete-build/example/witness.json concrete-build/example/witness.d15f
cmp cert/block-50000-10-1-7.d15f concrete-build/example/witness.d15f
```

Run this example once, after any concrete checks in the same extraction.
The encoder accepts only the referenced arrays, with or without gzip.
It checks the input digest even for weights it derives instead of storing.
Different XZ implementations may encode the same contents differently.
The exact byte comparison above is an additional same-encoder check.
