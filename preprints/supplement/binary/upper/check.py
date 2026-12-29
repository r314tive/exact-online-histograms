from pathlib import Path
import runpy,sys
from fractions import Fraction as Q
D=8
base=Path(__file__).resolve().parent
ver=runpy.run_path(str(base/'verify_upper.py'))
cross=runpy.run_path(str(base/'cross_upper.py'))
words=ver['words']
swap=ver['swap']
def savings(start,kind):
    name=kind+'-%d%d.json'
    c=tuple(start.count(a)for a in 'AB')
    a=ver['verify'](name%c,c,D)
    assert a==cross['replay'](start,D,name)
    return {w:sum(a[w[:j]]for j in range(D))for w in words('AB',D-1)}
def coeff(f):
    r=0
    for j in reversed(range(D-1)):
        d=max(abs(f[w+'A']-f[w+'B'])for w in words('AB',j))
        r+=d*Q(2*j+7,2)
        f={w:(f[w+'A']+f[w+'B'])/2 for w in words('AB',j)}
    return f[''],r
def assess(kind):
    aa,ab=savings('AA',kind),savings('AB',kind)
    F={};T={};U={}
    for w in words('AB',D-1):
        x=aa[w];y=aa[swap(w)];z=(ab[w]+ab[swap(w)])/2
        F[w]=(x+y+2*z)/4;T[w]=(x-y)/2;U[w]=(x+y-2*z)/4
        assert F[w]+T[w]+U[w]==x and F[w]-T[w]+U[w]==y and F[w]-U[w]==z
    G,A=coeff(F)
    q,B=coeff(T)
    assert q==0
    t=max(map(abs,T.values()));u=max(map(abs,U.values()))
    C=A+B/10+Q(7,4)*t+Q(15,8)*u
    H=sum(Q(1,j+3)for j in range(D))
    upper=Q(1,2)-G/H
    for name,val in zip(('G','L(F)','L(T)','norm(T)','norm(U)','C','H','bound'),(G,A,B,t,u,C,H,upper)):
        print(name,val,float(val))
    assert G==Q(1300448253921737,224210188238198400)
    assert C==Q(176368947671755625130927993960162735736185371,297638638308445819824369636789745237004352000)
    assert C<Q(593,1000)<H/2 and upper==Q(158894172350394223,320389241208631920)<Q(495942,10**6)
    return upper
if __name__=='__main__':assess(sys.argv[1]if len(sys.argv)>1 else 'opt')
