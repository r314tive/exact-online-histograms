"""Direct finite test of the key step of inequality (2), after fixing the third rank."""
from itertools import combinations
from math import comb, lcm
from pathlib import Path
import runpy
import sys

if not __debug__:
    raise RuntimeError("Run without -O")

audit = runpy.run_path(str(Path(__file__).with_name('check.py')))
ds = audit['tables'](Path(sys.argv[1]) if len(sys.argv)>1 else audit['SOURCE'])
F,T,U = audit['cycle_values'](ds)
words = audit['strings']


def differences(f):
    unit = 128*lcm(*(v.denominator for v in f.values()))
    v = {w:int(unit*x) for w,x in f.items()}
    for j in range(6,-1,-1):
        for p in words(j):
            a,b = v[p+'A'], v[p+'B']
            assert (a+b)%2 == 0
            v[p] = (a+b)//2
    delta = {p:v[p+'A']-v[p+'B'] for j in range(7) for p in words(j)}
    sup = [max(abs(delta[p]) for p in words(j)) for j in range(7)]
    explicit = {w:tuple(2*(v[w[:j+1]]-v[w[:j]]) for j in range(7)) for w in words(7)}
    return delta, sup, explicit, {w:2*(v[w]-v['']) for w in words(7)}


data = [differences(f) for f in (F,T)]
count = 0
for L in range(7,11):
    choose7 = list(combinations(range(L),7))
    choose6 = list(combinations(range(L),6))
    for w in words(L):
        B = [0]
        for x in w:
            B.append(B[-1] + (1 if x=='A' else -1))
        obs = [''.join(w[i] for i in idx) for idx in choose7]
        residuals = []
        size = [0]*7
        for idx in choose6:
            u = (-1,)+idx+(L,)
            v = ''.join(w[i] for i in idx)
            gap = tuple(B[u[j+1]]-B[u[j]+1] for j in range(7))
            residuals.append((v,gap))
            for j,z in enumerate(gap):
                size[j] += abs(z)
        for delta, sup, explicit, total in data:
            # First form expectations over all 7-subsets, with the reset fixed.
            stages = [sum(col) for col in zip(*(explicit[v] for v in obs))]
            assert sum(stages) == sum(total[v] for v in obs)
            # Regroup by the six survivors, summing signs before taking absolute values.
            grouped = [sum(delta[v[:j]]*gap[j] for v,gap in residuals) for j in range(7)]
            assert stages == grouped
            assert all(abs(grouped[j]) <= size[j]*sup[j] for j in range(7))
            count += 7
    print('Interior length',L,'all',2**L,'words,',comb(L,7),'seven-subsets,',comb(L,6),'six-subsets: PASS')
print('Exact signed regroupings and absolute bounds',count,'PASS')
