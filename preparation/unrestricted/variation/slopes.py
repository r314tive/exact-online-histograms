"""Exact checks for the symmetrized shift bound. No machine data needed."""
from pathlib import Path
from itertools import permutations,product,combinations
from fractions import Fraction as D
from hashlib import sha256
import runpy
if not __debug__:raise RuntimeError('Assertions required')
home=Path(__file__).resolve().parent
sy=runpy.run_path(str(home/'regular.py'))
I,E,A=(sy[t]for t in ('I','E','A'))
def shift_slopes():
    # Ideals of the 3-cube. A subset is in the ideal if its sum of interval
    # lengths does not exceed spare. Including ties consistently is enough.
    masks=[(1,*w,0)for w in product((0,1),repeat=6)]
    ideals=[f for f in masks if all(f[a]>=f[b]for a,b in product(range(8),repeat=2)if a&b==a)]
    assert len(ideals)==18
    slopes=set()
    for f in ideals:
        for a,b in product((1,-1),repeat=2):
            for x,y in product((0,-a),(0,-b)):
                L=(0,a,b);U=(0,x,y)
                S=[0]*3
                for order in permutations(range(3)):
                    r=0;out=[0]*3
                    for i in order:
                        if not f[r]:out[i]=L[i]
                        elif f[r|1<<i]:out[i]=U[i]
                        else:out[i]=-sum(L)+sum(L[j]-U[j]for j in range(3)if r>>j&1)+L[i]
                        r|=1<<i
                    assert sum(out)==0
                    for j in range(3):S[j]+=out[j]
                slopes.add(tuple(S))
    assert len(slopes)==31
    print('PASS 18 ideals, 288 derivative cases, 31 shift gradients')
    return slopes
def test_slopes():
    # Scale dp, dx, dy by 12 so midpoint and symmetrization are integral.
    d={1:12,2:-12,3:0,4:0}; peak=0; nc=0
    for s in shift_slopes():
        def X(i,j):
            e=sy['pair'](i,j)
            v=(e if 1 in e else sy['other'](*e))[1]
            return d[i]+d[j]+2*s[v-2]
        assert all(sum(X(i,j)for j in I if i!=j)==2*d[i]for i in I)
        for i,j in A:
            u,v=sy['other'](i,j)
            roots=[(0,),(X(i,j),)]
            for c,k in ((u,v),(v,u)):
                l=(0,X(i,j)-2*d[i],2*d[j]-X(j,k))
                b=(X(i,j),2*d[j],-X(i,c))
                assert all((r+t)%2==0 for r,t in product(l,b))
                roots.append([(r+t)//2 for r,t in product(l,b)])
            for values in product(*roots):
                nc+=1
                peak=max(peak,*(abs(4*z-sum(values))for z in values))
    assert peak==72 and nc==31*12*81
    print('PASS',nc,'arc and formula combinations. |4Y−sum Y| <=',peak//12,'hence 2/3')

if __name__=='__main__':test_slopes()
