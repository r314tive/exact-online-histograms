"""Rebuild case 50000 of J9 in memory from the published V3 supplement.

Run python3 -IBS independent50000.py [--zip PATH] [--data DIRECTORY].
With --data, compare every byte with DIRECTORY/50000.d15j9.

Only the published V3 reader is shared. This check derives row balances
from the expanded source, so it tests the ranks and transport on this case,
not the independent recovery of the balances from the case-wide ledger.
"""
import argparse
from collections import defaultdict
from hashlib import file_digest, sha256
import io
from itertools import permutations
from math import comb, prod
from pathlib import Path
import sys
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
CASE = '50000'
ZIP_SHA = '85f66e3e25d60d1b2b7026c3778345ad1e42c5daebd85fdaef629ce6b827ff9b'
DECODER_SHA = '85100748e62c60e46eef52816f84f1e031311ead00380e2576324cf46603c932'
V3_SHA = 'e12e15da9679f053f068e165b3dd3e04a9b186e6b1a1cac5367be84883c295d4'
PRODUCT_SHA = 'e3ce6f63dbbefb9f5a879c67806142eab48a5eb2a75df9ecb76a42bdebc3d6d8'
J9_SHA = 'fead9ebdfe95bffe2fc965106613857d02bb6b54654bdd0d028fc41b1859f319'


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def source(path):
    decoder = (HERE / 'd15v3.py').read_bytes()
    check(sha256(decoder).hexdigest() == DECODER_SHA, 'V3 reader identity')
    with path.open('rb') as stream:
        check(file_digest(stream, 'sha256').hexdigest() == ZIP_SHA, 'supplement identity')
        stream.seek(0)
        with ZipFile(stream) as archive:
            check(archive.read('codec/d15v3.py') == decoder, 'published V3 reader')
            raw = archive.read('codec/data/50000.d15v3')
    check(len(raw) == 266097 and sha256(raw).hexdigest() == V3_SHA, 'V3 identity')
    return raw


def multiplicity(answer, g, history):
    groups = defaultdict(list)
    for i, count in enumerate(answer):
        if i not in history:
            groups[CASE[i], g[i]].append(count)
    return prod(len(set(permutations(group))) for group in groups.values())


def subset_rank(bits):
    selected = (i for i, bit in enumerate(bits) if bit)
    return sum(comb(i, j) for j, i in enumerate(selected, 1))


def pattern_rank(column, charge, tiny):
    if tiny:
        mask = sum(bit << j for j, (_, bit) in enumerate(column))
        return sum(sum(a * ((m >> j) & 1) for j, (a, _) in enumerate(column)) == charge
                   for m in range(mask))
    one = [bit for a, bit in column if a == 1]
    triple = [bit for a, bit in column if a == 3]
    check(len(one) + len(triple) == len(column), 'unexpected odd charge')
    v = sum(triple)
    before = sum(comb(len(one), charge - 3*j) * comb(len(triple), j) for j in range(v))
    return before + subset_rank(one) * comb(len(triple), v) + subset_rank(triple)


def rank(fields, target):
    columns = defaultdict(list)
    for a, width, value in fields:
        check(0 <= value < 1 << width, 'field range')
        shift = (a & -a).bit_length() - 1
        for i in range(width):
            columns[shift+i].append((a >> shift, (value >> i) & 1))
    height = max(columns, default=-1) + 1
    path, cap = [0], [0]
    for k in range(height):
        value = path[-1] + sum(a * bit for a, bit in columns[k])
        check(value % 2 == (target >> k) % 2, 'source parity')
        path.append(value // 2)
        cap.append((cap[-1] + sum(a for a, _ in columns[k])) // 2)
    check(path[-1] == target >> height, 'source terminal carry')
    suffix = [int(j == path[-1]) for j in range(cap[-1] + 1)]
    index = 0
    for k in reversed(range(height)):
        column = columns[k]
        top = sum(a for a, _ in column)
        chosen = sum(a * bit for a, bit in column)
        # Every coefficient is at most 2**len(column). Evaluate the
        # polynomial at 2**128 to obtain all coefficients without overlap.
        check(len(column) < 128, 'coefficient slot width')
        packed = prod(1 + (1 << (128*a)) for a, _ in column)
        counts = [(packed >> (128*t)) & ((1 << 128)-1) for t in range(top+1)]
        check(sum(counts) == 1 << len(column), 'column count')
        position = pattern_rank(column, chosen, len(fields) <= 3)
        check(0 <= position < counts[chosen], 'pattern rank')
        parity = (target >> k) & 1

        def prefix(carry, stop):
            return sum(counts[t] * suffix[(t+carry)//2]
                       for t in range(parity ^ (carry & 1), stop, 2))

        index += prefix(path[k], chosen) + position * suffix[path[k+1]]
        suffix = [prefix(j, top+1) for j in range(cap[k]+1)]
        check(index < suffix[path[k]], 'row rank')
    return suffix[0], index


def reconstruct(dv, raw):
    stream = io.BytesIO(raw)
    case, scale, header = dv.header(stream, dv.V3)
    n, body = dv.read_frame(stream)
    check(case == CASE and n > 0 and dv.read_frame(stream)[0] == 0, 'single positive frame')
    structure, tail = dv.inflate(body[1:], True)
    prefix = body[:len(body)-len(tail)]
    controls = dv.fields(structure)[7]
    rejected, pos = dv.one(controls, 0)
    check(rejected == 0, 'this case has no rejected V3 equations')
    selectors = iter(controls[pos:])
    cols = dv.fields(dv.expand_frame(case, scale, body))
    quotients = dv.words(cols[9])
    residues = dv.words(cols[10])
    check(len(quotients) == len(residues), 'coordinate lengths')
    jumps = dv.ints(cols[4])
    masks = dv.mask_iter(cols[5], 16)
    actions = dv.mask_iter(cols[8], 12)
    # All PARTIAL slots disappear from the new tail. Only V3's non-row
    # omissions need to be recovered from its original equation schedule.
    hidden = {i for _, i, _, _ in dv.Structure(case, scale, cols).equations()}
    cursor = offset = original_bits = 0
    rows = []
    for tag in cols[2]:
        if tag:
            g = cols[1][offset:offset+5]
            size = cols[1][offset+5]
            history = cols[1][offset+6:offset+6+size]
            offset += 6 + size
        if tag == 1:
            pivot = next(selectors)
            slack = None
            fields = []
            mass = 0
            for j, label in enumerate(dv.bits(next(masks)), 1):
                check(cursor not in hidden, 'overlapping omissions')
                hidden.add(cursor)
                q, r = quotients[cursor], residues[cursor]
                cursor += 1
                a = multiplicity(dv.ANSWER[label], g, history)
                if j == pivot:
                    check(scale % a == 0, 'pivot divisibility')
                    slack = (a * (q*scale+r) - 1) // scale
                elif q > 1:
                    d = q.bit_length() - 1
                    x = q - (1 << d)
                    fields.append((a, d, x))
                    mass += a*x
                    original_bits += d
            check(slack is not None and slack >= 0, 'one positive prior omission')
            target = mass + slack
            if target:
                fields.append((1, target.bit_length(), slack))
            rows.append((size, *rank(fields, target)))
        elif tag in (0, 4):
            for _ in range(1 if tag == 0 else next(actions).bit_count()):
                if not next(jumps):
                    cursor += 1
        else:
            check(tag == 2, 'record type')
    check(offset == len(cols[1]) and cursor == len(quotients), 'coordinate consumption')
    check(all(next(it, None) is None for it in (selectors, jumps, masks, actions)), 'unused input')

    # A stable sort preserves source order for ties. Accumulate in a
    # single pass, independently of the balanced product tree.
    product = 1
    index = separate = 0
    for _, count, digit in sorted(rows, key=lambda row: row[0]):
        separate += (count-1).bit_length()
        product *= count
        index = index*count + digit
    width = (product-1).bit_length()
    check(0 <= index < product, 'case rank')
    product_bytes = product.to_bytes((product.bit_length()+7)//8, 'little')
    product_sha = sha256(product_bytes).hexdigest()
    check(product_sha == PRODUCT_SHA, 'product identity')
    check((len(rows), original_bits, separate, width) == (2065, 877108, 876713, 876512),
          'case counts')
    # The leading one of each visible quotient is implicit. Concatenate
    # the remaining bits least significant first, then align the frame.
    bits = ''.join(format(q, 'b')[:0:-1] for j, q in enumerate(quotients)
                   if j not in hidden and q > 1)
    reduced = prefix + int(bits[::-1] or '0', 2).to_bytes((len(bits)+7)//8, 'little')
    output = (b'D15J9\n' + header + str(len(reduced)).encode('ascii') + b'\n' +
              reduced + b'0\n' + index.to_bytes((width+7)//8, 'little'))
    check(len(output) == 266023 and sha256(output).hexdigest() == J9_SHA, 'J9 identity')
    print('50000 prior', len(rows), 'inputBits', original_bits, 'separateBits', separate,
          'jointBits', width, 'bytes', len(output))
    print('SHA256 V3', sha256(raw).hexdigest())
    print('SHA256 product', product_sha)
    print('SHA256 J9', sha256(output).hexdigest())
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--zip', type=Path, default=HERE.parent/'EF/upload/private-weights-lean.zip')
    parser.add_argument('--data', type=Path, help='directory containing 50000.d15j9')
    args = parser.parse_args()
    raw = source(args.zip)
    sys.path.insert(0, str(HERE))
    import d15v3 as dv
    output = reconstruct(dv, raw)
    if args.data is not None:
        check(output == (args.data/'50000.d15j9').read_bytes(), 'different J9 bytes')
        print('IDENTICAL 50000.d15j9')
    print('PASS 50000 independent Python reconstruction')


if __name__ == '__main__':
    main()
