"""Connect the twelve residual projections of the paper to Lean.

No external packages. The selected columns only provide a right inverse
of eleven projected rows. The remaining support tests are done again
inside Lean on the full integer matrix. Use --emit to print the block.
"""
from pathlib import Path
from collections import Counter
from fractions import Fraction as Q
from math import lcm
import argparse,runpy,sys,contextlib
if not __debug__:raise SystemExit('Assertions required')
root=Path(__file__).resolve().parents[1]
def data():
    helper=runpy.run_path(str(root/'paper-review'/'fixed-rank.py'))
    with contextlib.redirect_stdout(sys.stderr):
        rows=helper['data']()
    ids=[(75,0)]+[(75,i) for i in range(1,5)]+[(132+2*i,-1) for i in range(1,5)]+[(119,2),(129,1),(132,1)]
    scales=[336]*5+[504]*4+[6048]*3
    a=[]
    for ab,s in zip(ids,scales,strict=True):
        f=Counter(helper['flex'](rows[ab]))
        x=[s*f[c,j] for c in range(5) for j in range(5)]
        assert all(w>=0 and int(w)==w for w in x)
        a.append(list(map(int,x)))
    return a
def dual(a):
    # Apply row operations to [A | I] to find selected columns.
    n=len(a)
    m=len(a[0])
    b=[[Q(w) for w in row]+[Q(int(i==j)) for j in range(n)] for i,row in enumerate(a)]
    cols=[]
    for j in range(m):
        k=len(cols)
        if k==n:break
        p=next((i for i in range(k,n) if b[i][j]),None)
        if p is None:continue
        b[k],b[p]=b[p],b[k]
        b[k]=[w/b[k][j] for w in b[k]]
        for i in range(n):
            if k!=i:b[i]=[x-b[i][j]*y for x,y in zip(b[i],b[k],strict=True)]
        cols.append(j)
    assert len(cols)==n
    den=lcm(*(x.denominator for row in b for x in row[m:]))
    v=[[0]*n for _ in range(m)]
    for j,row in zip(cols,b,strict=True):
        v[j]=[int(x*den) for x in row[m:]]
    assert all(sum(x*v[k][j] for k,x in enumerate(row))==den*(i==j)
               for i,row in enumerate(a) for j in range(n))
    return v,den
def functional(i):
    out=[0]*25
    if i in (6,7,8):
        j=i-4
        t=next(n for n in (2,3,4) if n!=j)
        for a,b,w in [(1,0,1),(j,0,-1),(j,1,-3),(1,j,3),(t,1,2),(t,j,-2)]:
            out[5*a+b]=w
    return out
def render():
    a=data()
    v,d=dual(a[1:])
    w=[20]+[2]*4+[-7]*4+[0]*3
    f=[functional(i) for i in range(12)]
    assert all(sum(row[x]*r for r,row in zip(w,a,strict=True))==0 for x in range(25))
    for j in (6,7,8):
        assert all(sum(a[i][x]*f[j][x] for x in range(25))==0 for i in range(12))
        assert all(f[j][x]>=0 or a[1][x]*a[j][x]==0 for x in range(25))
    def vector(v):return '!['+', '.join(map(str,v))+']'
    def matrix(a):return '!['+',\n   '.join(vector(row) for row in a)+']'
    return ('-- BEGIN EXACT DATA\n'
            'def block : Fin 12 → Fin 25 → ℤ :=\n  '+matrix(a)+'\n\n'
            'def coeff : Fin 12 → ℤ := '+vector(w)+'\n\n'
            'def probe : Fin 12 → Fin 25 → ℤ :=\n  '+matrix(f)+'\n\n'
            'def scale : ℤ := '+str(d)+'\n\n'
            'def dual : Fin 25 → Fin 11 → ℤ :=\n  '+matrix(v)+'\n'
            '-- END EXACT DATA\n')
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit',action='store_true')
    a=parser.parse_args()
    text=render()
    if a.emit:
        print(text,end='')
    else:
        source=(root/'lean/Separation.lean').read_text(encoding='utf-8')
        assert source.count(text)==1
        print('PASS 12 x 25 residuals, scaled rows and exact dual reproduced in Separation.lean')
