"""Write a proposal of 324 field identities for the uniform source.
The numeric answer and all the links are checked by the Lean kernel.
"""
from fractions import Fraction as F
from math import comb, prod

def generate():
    ys = {(0,)*5}
    layers = []
    for _ in range(15):
        layers.append(sorted(ys))
        ys = {tuple(sorted(v[:i]+(v[i]+1,)+v[i+1:],reverse=True)) for v in ys for i in range(5)}
    names, values = {}, {}
    script = ['import Five', '', 'namespace Draws.Five', '', 'set_option maxHeartbeats 1500000', '']
    for n in reversed(range(15)):
        for v in layers[n]:
            name = 'a' + str(len(names))
            names[v] = name
            score = F(prod(v[1:]),comb(n+1,5)) if n >= 5 else F(0)
            children = []
            if n < 14:
                for i,x in enumerate(v):
                    j = v.index(x)
                    w = v[:j]+(x+1,)+v[j+1:]
                    score += values[w]/5
                    children.append(f'    (child {j} {names[w]} (by decide +kernel))')
            values[v] = score
            vector = '!['+', '.join(map(str,v))+']'
            script.append(f'private theorem {name} : future {n} {15-n} {vector} = {score} :=')
            if n == 14:
                script.append('  last (by decide +kernel)')
            else:
                script += ['  close',*children,'    (by decide +kernel)']
            script.append('')
    zero = (0,)*5
    assert len(names)==324 and values[zero]==F(3035774897,47607421875)
    script += ['theorem uniform15 : envelope (fair A ℚ) 15 = 3035774897 / 47607421875 := by',
               '  rw [origin, show (0 : X) = ![0,0,0,0,0] by decide +kernel]',
               '  exact '+names[zero], '', 'end Draws.Five','']
    return '\n'.join(script)

if __name__ == '__main__':
    print(generate(),end='')
