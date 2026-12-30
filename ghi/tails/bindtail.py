"""Write the checked integer representing the CSV with 35 bits per count.

The first row has index 0. Missing indices have multiplicity 0. The order
is increasing and the least significant digit is the coefficient at 0.
"""
import hashlib
from pathlib import Path

EXPECTED = '436b70bb00dfe69ffa4595ba67bf71c2a2b79a9bad8a6068c7438baab03d32d0'


def read(path):
    raw = Path(path).read_bytes()
    if hashlib.sha256(raw).hexdigest()!=EXPECTED:
        raise ValueError('wrong CSV')
    last = -1
    total = packed = 0
    lines = raw.decode('ascii').splitlines(keepends=True)
    for line in lines:
        k,v = map(int,line.split(','))
        if line != f'{k},{v}\n' or not last<k<=30482 or not 1<=v<(1<<35)-1:
            raise ValueError('bad row',k)
        packed |= v << (35*k)
        total += v
        last = k
    if len(lines)!=8035 or total!=5**15 or last!=30482:
        raise ValueError('wrong totals')
    again = []
    current = packed
    for i in range(30483):
        count = current & ((1<<35)-1)
        current >>= 35
        if count:
            again.append(f'{i},{count}\n')
    if ''.join(again).encode('ascii')!=raw or current:
        raise ValueError('digit extraction')
    return packed


def literal(z):
    if z.bit_length() <= 2048:
        return f'0x{z:x}'
    shift = 2048*((z.bit_length()+4095)//4096)
    return '((' + literal(z >> shift) + f' <<< {shift}) +\n' + literal(z & ((1<<shift)-1)) + ')'


def generate(path):
    code = read(path)
    return '\n'.join(['import PackedTable', '', 'namespace Draws.Distribution','',
        'set_option maxHeartbeats 1500000','',
        'def supplied : ℕ :=\n  '+literal(code).replace('\n','\n  '), '',
        'theorem supplied_eq : table15 = supplied := by decide +kernel', '',
        'theorem certificate (t : ℚ) :',
        '    Path.tailPr (fair Five.A ℚ) 15 margin t = (read supplied (cut t) : ℚ) / 5^15 := by',
        '  rw [exact_tail,supplied_eq]', '',
        'end Draws.Distribution',''])


if __name__ == '__main__':
    print(generate(Path(__file__).with_name('words.csv')),end='')
