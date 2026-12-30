"""Propose the 324 distinct prefix histograms for a packed tail certificate.
Every link, integer increment, symmetry and summation is checked in Lean.
"""
from functools import lru_cache
from math import comb, prod


def generate():
    lines = ['import Rows', '', 'namespace Draws.Distribution', '',
             'set_option maxHeartbeats 1500000', '']
    codes = []

    @lru_cache(None)
    def visit(x):
        n = sum(x)
        delta = 0 if n<5 else (72072//comb(n+1,5))*prod(x[1:])
        moves = []
        if n<14:
            for a in x:
                j = x.index(a)
                child = visit(x[:j]+(a+1,)+x[j+1:])
                moves.append((j,child))
        idx = len(codes)
        codes.append(idx)
        vector = '!['+', '.join(map(str,x))+']'
        name = f'k{idx}'
        lhs = '('+'+'.join(f'k{k}' for _,k in moves)+')' if moves else '5'
        # Each code has a single arithmetic definition, referenced from its parents.
        lines.append(f'private def {name} : ℕ := {lhs} <<< (35*{delta})')
        lines.append(f'private theorem row{idx} : packed {15-n} {n} {vector} = {name} := by')
        lines.append(f'  unfold {name}')
        if n==14:
            lines.append('  exact leaf (by decide +kernel)')
        else:
            lines.append('  exact join')
            for j,k in moves:
                lines.append(f'    (descend {j} row{k} (by decide +kernel))')
            lines.append('    (by decide +kernel)')
        lines.append('')
        return idx
    last = visit((0,)*5)
    assert last == 323
    lines += ['def table15 : ℕ := k323', '',
              'theorem table15_eq : packed 15 0 0 = table15 := by',
              '  rw [show (0 : Five.X) = ![0,0,0,0,0] by decide +kernel]',
              '  exact row323', '',
              'theorem exact_tail (t : ℚ) :',
              '    Path.tailPr (fair Five.A ℚ) 15 margin t = (read table15 (cut t) : ℚ) / 5^15 := by',
              '  rw [tail_formula,table15_eq]', '',
              'end Draws.Distribution', '']
    return '\n'.join(lines)


if __name__ == '__main__':
    print(generate(),end='')
