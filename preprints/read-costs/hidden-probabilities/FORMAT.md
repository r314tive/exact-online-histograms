# D15V3 witness format

This supplement carries seven finite rational witnesses for the sample size and alphabet size five, through position fifteen. Each compressed file represents a fixed JSON array with a specified byte order and rational spelling. Decoding recovers those bytes, including the order of records. Gzip headers are outside the format.

Verify the SHA-256 manifest of the **whole files**. The mantissa bytes are outside the XZ checksum. The representation is not unique. An inventory inside a ZIP detects changes relative to that inventory. Verifying the ZIP against an independently supplied digest also binds that inventory.

| Representation | Bytes for all seven files |
| --- | ---: |
| Canonical JSON | 4,179,673,922 |
| Original JSON.gz | 520,036,476 |
| D15F1 with derived stop entries | 90,247,279 |
| D15Q2 with shared read weights | 79,111,565 |
| D15V3 with frame-local equations and packed quotients | 74,624,644 |

The bundle contains only the V3 data. [PREVIOUS.md](PREVIOUS.md) describes the earlier residual reconstruction. [codec/repack.py](codec/repack.py) builds F1, Q2 and V3 in order from a reference JSON input. [codec/unmix.py](codec/unmix.py) decodes V3 directly to JSON. [codec/d15v3.py](codec/d15v3.py) maps a single V3 frame back to its Q2 columns. [codec/verified.json](codec/verified.json) binds V3 and decoded lengths, counts and hashes. [codec/transport.json](codec/transport.json) also records Q2 and uncompressed frame digests.

## Outer layout

All decimal lines are canonical ASCII terminated by LF. Start with `D15V3`, the five digits of the initial histogram c, then the positive integer scale R. For each frame store its signed decimal length and exactly the absolute number of bytes of the frame body. A positive length means the frame contains at least one PARTIAL group. A negative length allows the first pass to skip the frame. A single `0` line followed by EOF ends the stream.

For a body beginning with XZ magic `FD 37 7A 58 5A 00`, inflate the single stream directly to a Q2 frame. Otherwise the first byte selects raw (0) or compact (1) literal keys. Read exactly one XZ stream next. The remaining bytes are the mantissa stream. The reference encoder uses LZMA2 preset 6 with lc = 2 and pb = 0 for this inner stream and ordinary XZ preset 6 for Q2. It uses V3 only for a strict reduction and verifies equality of the inverse with the original columns before selecting a frame. All 37 frames of this release use the new encoding. Other liblzma builds can encode equivalent columns differently.

An inflated frame begins with eleven little-endian unsigned 32-bit lengths and their eleven concatenated columns, numbered 0 to 10. For fixed-width records a byte plane contains the same byte position from every record in order. Planes start with byte 0. Unsigned variable-length integers give seven low-order bits per octet, lowest group first. A high bit of one indicates another octet follows. Use shortest encodings and values below 2⁶⁴.

## Q2 columns

The V3 step changes only columns 0, 7, 9 and 10. To invert it one first needs the Q2 structural interpretation. Histograms with a specified total are ordered lexicographically by their five coordinates. Coordinates in g are genuine counts, including the value 5. Encoded actions and letters in h use 0 through 4 for letters and 5 for a skipped letter, which is written as −1 in JSON.

| Column | Unpacked Q2 contents |
| ---: | --- |
| 0 | Literal key prefixes, one per line including LF |
| 1 | Each nonliteral group has five bytes of g, a one-byte length of h, then h |
| 2 | One tag per group in record order, 0, 1, 2 or 4 |
| 3 | One action byte per ORBIT group |
| 4 | Backward distances for the shared numerical slots |
| 5, 6 | PARTIAL and FORCED answer masks, respectively, in 16 byte planes |
| 7 | Empty |
| 8 | ORBIT masks in 12 byte planes |
| 9, 10 | All fresh quotients and remainders in eight byte planes apiece |

Each mask is little-endian. Iterate set bits from least to most significant. A key prefix starts at the record's opening bracket and ends just before the closing bracket of its first element.

* Tag 0, LITERAL, consumes the next literal and one shared numerical slot. All keys other than X use this convention.
* Tag 1, PARTIAL, is a set of skip answers indexed by a nonempty 126-bit mask. It consumes one fresh weight per set bit. These weights do not participate in the distance history.
* Tag 2, FORCED, is also a skip answer mask. Each weight is reconstructed as a residual. It consumes no stored weight.
* Tag 4, ORBIT, gives a run of X read records. The action byte has a low five-bit mask for repeated old histograms and an optional high flag with value 32. The 90 useful bits of column 8 contain a 65-bit seed mask followed by 25 squarefree bits. The two parts are described below.

For each shared numerical slot read one distance from column 4. Zero consumes a fresh weight, a positive number copies that many slots back in the shared history. Append the resulting value to this history in either case. The history is reset at every frame. Fresh slots, including the unshared PARTIAL weights, are numbered in visit order within the frame. A fresh positive integer w is stored in Q2 as two unsigned 64-bit values a,r with `w = aR + r` and `0 ≤ r < R`. The unit of probability one is `U = 72072 · 10^12 R < 2^108`.

### Old responses and orbits

For a read action a, subtract its unit vector from the answer y to get z of total four. For the 65 possible z with a repeated letter, form blocks of coordinate indices outside h having equal pairs (cᵢ,gᵢ). Each block may be permuted. To obtain the minimum representative, sort the counts within each block in increasing order.

On the first occurrence of a nonempty seed set in context (g,h), take one shared slot per low set bit of the 65-bit seed mask and retain the mask and values in a dictionary indexed by that context. The indices are ordinals of z within the 65 repeated types. A later run using the saved set has flag 32, no seed bits and no new seed values. The encoder checks identical sets and values on reuse. **This dictionary persists across frames**, in contrast to the distance history.

For each marked action in ascending order, require it be the first member of its block if it belongs to one. For each repeated z in ascending order form y by adding the action. Keep y only if minimal under the blocks with the action fixed. Its weight is that of the minimal z under the original blocks if this seed is present. Skip it otherwise. The decoder checks coverage of the mask and the actions.

The other five old responses have all counts 0 or 1. Index them by the missing letter j. Bit `65 + 5a + j` identifies an action and such a response. These bits consume shared slots after the seeds, including on dictionary hits. Merge the two parts in sorted (action, answer) order and use the key `["X",g,h+[a],y]`. For a skip replace a with −1. The encoder verifies the exact run, including ordering, before erasing an action. Diagonal symmetry alone is insufficient.

## V3 substitutions

The structural columns fix the numerical slot count and the order of all possible eliminations without consulting a stored weight. Restore literal keys first. Decode the controls next to identify the omitted slots. Decode the retained integers and reconstruct missing ones in order. Clear column 7 and reconstruct the two full Q2 numerical columns.

### Literal keys
If column 0 is empty or the inverse comparison fails, flag 0 keeps the original bytes. Flag 1 is allowed only after reconstructing the literal column exactly.

* Cases 50000, 41000, 32000 and 31100 use eight byte planes. A record begins with `8*kind+t` for b, T and o numbered 0, 1 and 2, followed by five bytes of g. A b record has two zero bytes. For the other records the next byte is the action, with 5 denoting skip. The final byte of o is the ordinal among lexicographically sorted five-coordinate histograms summing to five. For T start at g, increment the action coordinate if it is read, and decrement the final byte's coordinate unless it is 5.
* Cases 11111, 21110 and 22100 preserve consecutive runs of P or R keys with identical history. Every b key is separate. Four little-endian 32-bit lengths specify the byte sizes of the run tags, histories, P bit planes and R bit planes. Those streams follow in order. The remaining bytes give five coordinates and one action per b. Tags are the ASCII octets b, P and R. Each history has a one-byte length and one byte per letter, using 5 only for skip. Histogram coordinates can themselves equal five.
* A P run has a 16-byte little-endian bit mask in the answer order above. An R run has an 8-byte mask. Its history has six letters. Enumerate retained histograms lexicographically with each coordinate from zero through its multiplicity in the first five letters. For each histogram take the last action, then a skip if the last action was a read. The support has at most 64 candidate pairs. Within each run emit the set bits in increasing order and reconstruct canonical JSON key prefixes terminated by LF.

### Retained quotients and remainders

Column 9 gives one bit length n per retained quotient in fresh-slot order. Values 0 and 1 denote themselves and consume no extra bits. Otherwise `2 ≤ n ≤ 64`. Restore the leading one at position n−1. Read the next n−1 bits of the external mantissa stream in order, least significant bit first, for positions 0 through n−2. This stream is packed continuously across octets with low bits first and no alignment between values. Require zero unused bits at the high end of its final octet and no extra octets.

Column 10 starts with two little-endian 32-bit lengths for the varint gap and denominator streams. After the two streams the remaining bytes hold varint numerators. Start the previous nonzero index at −1. Each gap is the number of zero entries before the next nonzero remainder. Write p/d in lowest terms for r/R. Require equal stream counts, legal indices, 0 < p < d, d dividing R, and gcd(p,d) = 1. Fill `p · (R / d)` exactly at the chosen index. Other remainders are zero. The encoder uses the counts **after** omitting eligible slots.

## Structural schedule

1. Visit original tags in order, even when literals follow numerical groups. Resolve non-PARTIAL distances to fresh slot addresses. Zero introduces a new slot. Nonzero reuses the address that many positions back in the local reference history. PARTIAL consumes one new slot per answer without entering that history. FORCED consumes none. An ORBIT with a previously stored seed does not consume new seed slots. Treat seed availability and reference history as frame-local when generating optional equations.
2. With c, g and history h fixed, coordinates outside h and with the same pair (cᵢ,gᵢ) are interchangeable. For a fixed read action also fix its coordinate. A response's multiplicity within a block is the block factorial divided by the product of factorials of counts of equal answers. Multiply over blocks. Use exact integer coefficients and sum all occurrences of an aliased slot before selecting any pivot.
3. For each FIVE response the answer is the all-one histogram plus the action unit vector minus one missing-coordinate unit vector. The multiplicity equals 1 if that missing coordinate is fixed. Otherwise it is the size of its interchangeable block after fixing the action. Aggregate by (g,h) and action over the current frame. Subtract the row of the smallest present action from the other present actions in increasing order. When all actions share a complete common seed part, this subtraction cancels that part. A local test still checks the resulting equation irrespective of completeness.
4. Visit contexts in first occurrence order. In each nonzero difference take the largest address with a nonzero coefficient. Keep just the first equation per such address. Emit this set in increasing address order. Every dependency in these rows then has smaller address. Mark all addresses touched by emitted rows as used, even if a later equality check rejects that row.
5. Next consider the literal balances in `Structure.literal_sums`. Split cases visit P by stable increasing history length. A first full skip subtracts the sums of proper subwords from the known total. Reads of the same parent compare with the first observed read. R skip compares with P at its history, and R reads compare with the first R read of the same parent. Block cases first compare o plus the skip row with the incoming b, then T with o. For each equation select the last still-unused target address with a nonzero coefficient and mark its entire row used. The order of addresses is the first appearance of each slot in the target row. A row without an eligible target is skipped.
6. For every emitted equation, check the exact signed weighted sum against its candidate constant. If they differ, retain the original value and record the equation number as an exception. Only the structural schedule determines the equation numbers. The decoder reconstructs exactly that schedule before consulting the exception list.
7. For PARTIAL, reconstruct after the other equations, in stable increasing history length. Sum the skip answers with their multiplicities. Add the available canonical action-zero read mass. The candidate input is b at the first suffix position, otherwise the predecessor's read or partial skip as dictated by the last letter. A first skip from a fully known predecessor instead uses the known skip total less all proper subcontext sums weighted by binomial multiplicities. A missing dependency or failed equality retains the entire row. On success choose one slot, preferring a nonzero residue, then greater mass, then earlier position. Store its position explicitly. Partial slots are fresh and never referenced through distances. The ordered computation never reads an unresolved slot from a later row.

For a fully known skip with `zᵢ = cᵢ + gᵢ + countᵢ(h)`, use `unit / C(sum(z)+1,5)` multiplied by `C(sum(z),5)` plus the product of the four smallest entries of z, with both summands inside the multiplication. Proper partial rows come from replacing a retained histogram by a componentwise subhistogram and any subset of historical letters by skips. Their coefficient is the product of the corresponding binomial coefficients. Canonicalization sorts counts inside equal labels and orders tied coordinates by first occurrence in the remaining history.

## Control bytes and exact inverse

If every scheduled equation holds and no partial slot is selected, column 7 is empty. Otherwise write the varint number of rejected equations, followed by their zero-based index gaps in the same convention as remainder positions. If there are any selected partial slots, append one byte per PARTIAL group in tag order. Zero means keep the full row. Positive j removes its j-th slot with positions starting at one. If all those bytes would be zero they are omitted.

The inverse fills the retained slots, solves non-rejected scheduled equations, and finally solves the marked partial rows. For an equation with target i, coefficient d ≠ 0, right side t and known other terms, divide t less the sum of those terms by d. Require a zero remainder and a positive result within the mass bound. Every FIVE target only requires smaller indices, and every later target was excluded from earlier dependencies. Keeping the original target of a rejected equation cannot invalidate this ordering. Induction therefore gives the original unique integer for every removed slot. Recreate both complete numerical columns and clear column 7. The encoder directly compares the entire eleven-column frame including its header against the original.

These optional balances are predictions, checked per frame. The transport does not assert that every analogous policy satisfies them, or that the frame-local equations imply global correctness. The reference checks are designed for bounded, pinned research inputs. The command-line driver recognizes the seven D15 cases and verifies the relevant reference files. Decoder implementation limits are 64 MiB uncompressed per frame, 100,000,000 bytes for a compressed body, 710,000 fresh slots and 400,000 groups. They are implementation bounds for this experiment.

## Final JSON and verification

After restoring Q2 columns, visit frames twice. The first pass collects the PARTIAL records and does not dereference cross-frame seeds. The second pass visits every frame in order, restoring all dictionary references. Use the residual subtraction of [PREVIOUS.md](PREVIOUS.md) and [convert/verify_fold.py](convert/verify_fold.py) for the FORCED entries. A numerator w represents raw fraction `w/(10^12 R)`. Reduce by the gcd and print an integer when the denominator becomes one. Append `],"`, that spelling, and `"]` to each key prefix. Separate records by commas and surround them with brackets, with no whitespace or final newline.

In the measured conversion the 37 uncompressed Q2 frames contained 284,321,116 bytes. There were 13,604,571 fresh numerical slots, 192,571 successful omissions, including 155,780 FIVE eliminations. Ten frames used compact literal keys and 26 frames omitted at least one slot. One Pread candidate was rejected because it omitted a term in the preceding frame of type 21110. Restoring the original records and checking the model are independent of these empirical rates.

For a quick integrity check from the top of the extracted tree run `python3 -IBS check-files.py`. For full JSON lengths, hashes and counts run `python3 -IBS codec/unmix.py`. Optional direct comparison to the old gzip inputs uses `python3 -IBS codec/unmix.py --compare DIRECTORY`, where DIRECTORY contains the seven files named as in `convert/reference.json` with `.json.gz` replacing `.d15f`. The gzip originals are not required for the digest check or any Lean proof.

The optional command below verifies every reconstructed pre-XZ frame digest and also asks for byte identity of the old compressed Q2 files. Different XZ versions may fail the latter check even if the V3-to-JSON test succeeds. No Q2 files are written unless a fresh output directory is specified.

```sh
python3 -IBS codec/transport.py codec/data codec/q2.json --restore --v3-reference codec/transport.json
```

