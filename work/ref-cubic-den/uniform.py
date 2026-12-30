"""Independent signed-branch certificate for 11<=n<=32. No elimination."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from witness import R,floor_inv
if not __debug__:raise SystemExit('enable assertions')
def lower_w(k,h):
    # W(s) >= truncated W(s); invert only up to 57/100 < 1/sqrt(3).
    l,r=0,57*R//100+1
    while r-l>1:
        i=(l+r)//2
        if i*(R*R-i*i)*h<=k*R**3:l=i
        else:r=i
    return l
def run():
    total=0;margin=R
    for n in range(11,33):
        a,b=(4,125) if n==11 else (1,10*n) if n<30 else (11,125*n)
        assert 6*a*5<=b and 2*n*a*11<10*b and 2*(n-1)*a<b
        # (n-3)*L(6a/b)<1 by monotonicity.
        assert 6*a*(n-3)**3 < b*(n-4)*(2*n-7)
        for extra in [False,True]:
            # Grid parameter u=t*a/b on [a/b,6] or [a/b,.385].
            h=b*1000*2**36
            l=a*(h//b);r=385*(h//1000) if extra else 6*h
            def values(k):
                return floor_inv(k*b,h*a),floor_inv(k,h),lower_w(k,h) if extra else 0
            todo=[(l,r,values(l),values(r))]
            count=0
            while todo:
                l,r,(x,q,w),(y,d,e)=todo.pop()
                v=x+w-(n-1)*(d+1) if extra else R+n*q-y-1
                if v>0:
                    margin=min(margin,v);count+=1;continue
                k=(l+r)//2
                assert l<k<r
                mid=values(k)
                todo.extend([(l,k,(x,q,w),mid),(k,r,mid,(y,d,e))])
            total+=count
    print('PASS n=11..32. Positive segments',total,'margin in units 1/10^12',margin)
if __name__=='__main__':run()
