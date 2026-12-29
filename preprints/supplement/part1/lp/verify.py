"""Verify primal/dual optimality using only the Python standard library."""
from fractions import Fraction as Q
from pathlib import Path
import json
from model import model, starts

DATA = Path(__file__).with_name('certificates')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def verify(rows, x, y):
    require(len(rows) == len(y), 'wrong dual length')
    require(min(x) >= 0, 'negative primal variable')
    lhs = [Q(0)] * len(x)
    cost = Q(0)
    for j, ((sense, b, row), v) in enumerate(zip(rows, y)):
        acc = sum(x[i]*a for i, a in row.items() if x[i])
        if sense == '=':
            require(acc == b, f'primal equality row {j}, residual {acc-b}')
        else:
            require(v >= 0, f'negative dual variable at row {j}')
            require(acc >= b, f'primal inequality row {j}, residual {acc-b}')
        if v:
            for i, a in row.items():
                lhs[i] += v*a
            cost += b*v
    require(lhs[0] <= 1 and max(lhs[1:]) <= 0, 'dual infeasible')
    require(x[0] == cost, f'objectives differ: {x[0]} vs {cost}')
    return cost


def unpack(n, entries):
    vec = [Q(0)]*n
    for i, v in entries:
        require(type(i) is int and 0 <= i < n and vec[i] == 0, 'bad index')
        vec[i] = Q(v)
    return vec


def check(file):
    doc = json.loads(file.read_text())
    m, k, d = doc['m'], doc['K'], doc['D']
    require(file.stem == f'{m}-{k}-{d}', 'filename mismatch')
    expected = list(starts(m, k))
    require(expected == [tuple(rec['c']) for rec in doc['cases']], 'initial counts')
    values = []
    for c, rec in zip(expected, doc['cases']):
        columns, rows = model(c, d-k)
        value = verify(rows, unpack(len(columns), rec['x']), unpack(len(rows), rec['y']))
        values.append(value)
    print(f'{m}\t{k}\t{d}\t{max(values)}\t' + ' '.join(
        ','.join(map(str,c))+'='+str(v) for c,v in zip(expected,values)))


def corpus():
    grid = {(m,k,k+s) for k in range(2,9) for m in range(2,k+1) for s in (2,3)}
    grid.update((2,2,d) for d in range(6,10))
    grid.update([(2,3,7), (3,3,7), (3,3,8), (4,4,8), (4,4,9), (5,5,9)])
    files = sorted(DATA.glob('*.json'))
    missing = {f'{m}-{k}-{d}' for m,k,d in grid} - {f.stem for f in files}
    require(not missing, f'missing certificates {missing}')
    return files


if __name__ == '__main__':
    files = corpus()
    print('m\tK\tD\tDelta\tinitial counts and optimum')
    for file in files:
        check(file)
