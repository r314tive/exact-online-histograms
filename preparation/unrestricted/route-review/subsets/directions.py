"""One rational displacement for every possible support of a circulation on four vertices."""
from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('construct.py'))).items() if not k.startswith('_')})
def solve(rhs):
    A=[[m(pts[1,j][2],i,k)-m(pts[1,4][2],i,k) for j in I[:3]]+[v]
       for (i,k),v in zip(((1,2),(1,3),(2,3)),rhs)]
    for i in range(3):
        j=next(j for j in range(i,3) if A[j][i])
        A[i],A[j]=A[j],A[i]
        t=A[i][i]
        A[i]=[x/t for x in A[i]]
        for j in range(3):
            if i==j:continue
            u=A[j][i]
            A[j]=[x-u*y for x,y in zip(A[j],A[i])]
    v=[r[-1] for r in A]
    return v+[-sum(v)]
def check():
    got={}
    for rhs in product(range(-2,3),repeat=3):
        if not any(rhs):continue
        v=solve(rhs)
        a,b,c=rhs
        E0=[a,b,-a-b,c,a-c,b+c]
        supp=tuple(e for e,t in zip(combinations(I,2),E0) if t)
        if supp in got:continue
        got[supp]=v
        for (i,k),y in zip(combinations(I,2),E0):
            assert y==sum(t*m(pts[1,j][2],i,k) for t,j in zip(v,I))
    assert len(got)==14
    ref=(F(1,4),)*4
    for h in I:
        hist=defaultdict(int)
        for supp,v in got.items():
            w=[F(1,4)+x/(4*max(map(abs,v))) for x in v]
            out=fixed([interpolate(h,ref),interpolate(h,w)])
            assert out[0]==len(set().union(*supp)) and out[1]==sum(h in e for e in supp)
            hist[out]+=1
        print('PASS 14 changing edge sets at h',h,dict(hist))
    for l,a,t in [(2,1,4),(4,2,1)]:
        for middle in [None,F(1,4),F(1,2)]:
            ts=[F(0),F(1)] if middle is None else [F(0),middle,F(1)]
            def q(s):return [1-s,s/2,s/2,0] if l==2 else [0,0,s,1-s]
            rows=[interpolate(3,q(s)) for s in ts]
            intervals=[tuple(str(r) for r in (m(B,l,a)-m(B,a,t),m(B,l,a))) for _,(_,_,B) in rows]
            out=fixed(rows)
            print('PASS h=3, inactive leaf',l,'intervals',intervals,'d,k,epsilon,b',out)
            assert out==(4,2,int(middle==F(1,4)),6+int(middle==F(1,4)))
if __name__=='__main__':check()
