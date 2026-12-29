"""Optional cross-check of the two-step formula in the companion work."""
from fractions import Fraction as Q
import json
import sys
from model import model
from verify import DATA, require, unpack, verify

sys.path.insert(0, str(DATA.parent.parent / 'checks'))
from finite import price


def compare():
    total = 0
    print('m\tK\tD\tstarts checked\tDelta')
    for k in range(2, 9):
        for m in range(2, k+1):
            doc = json.loads((DATA / f'{m}-{k}-{k+2}.json').read_text())
            values = []
            for rec in doc['cases']:
                c = tuple(rec['c'])
                cols, rows = model(c, 2)
                actual = verify(rows, unpack(len(cols),rec['x']), unpack(len(rows),rec['y']))
                theory = Q(price(c), (k+1)*(k+2))
                require(theory == actual, f'formula discrepancy {c}: {theory} vs {actual}')
                values.append(actual)
            print(m,k,k+2,len(values),max(values),sep='\t')
            total += len(values)
    print(f'# Matched {total} fixed-prefix optima.')


if __name__ == '__main__':
    compare()
