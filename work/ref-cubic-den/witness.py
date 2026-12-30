"""Exact cubic obstruction for every n >= 49. Run with nice -n 15 python3 -IBS."""
if not __debug__: raise SystemExit('enable assertions')
B,Q,P,D=16449207,5325045,765405,10**9
R=10**12
def floor_inv(a,h,mid=False):
    """Integer k with f(k/R) <= a/h < f((k+1)/R) on the increasing branch.
    f(u)=u(u+1)(u+2) on [-1/3,16] or u(1-u^2) on [-1/2,1/2].
    """
    def le(k):
        y=k*(R*R-k*k) if mid else k*(R+k)*(2*R+k)
        return y*h<=a*R**3
    lo,hi=(-R//2,R//2) if mid else (-(R//3),16*R)
    assert h>0 and le(lo) and not le(hi)
    while hi-lo>1:
        k=(lo+hi)//2
        if le(k):lo=k
        else:hi=k
    return lo

def certify():
    assert 0<P<Q<B<D and 6*B*10<D and 6*Q*25<D
    assert 6*P*10<3*B
    assert 2*(B+19*Q+29*P)*3<D
    assert 6*(3*(B+19*Q)+10*29*P)<5*D
    assert 11*16*3*Q<5*D
    assert 4*(4*P+B+19*Q)<2*D and 2*29*P<D
    # Lower bound for extremal negative-branch defect at u=6.
    w=lambda d:floor_inv(6*d,D,True)
    y=lambda d:-floor_inv(-6*d,D)-1
    v=-w(B)-1-3*(w(Q)+1)+16*y(Q)+29*y(-P)
    print('negative external lower bound in units 1/10^12',v)
    assert v>0
    # u=t*b in [b,6], t= u/b. Compact monotone enclosures.
    J=2**42
    def vals(u):
        a=u
        h=J*D*B
        return (floor_inv(a*D,h),floor_inv(a*B,h),floor_inv(a*Q,h),
                floor_inv(-a*P,h),floor_inv(a*P,h,True))
    # Here u means the integer J*D*t*b.
    ll,rr=B*J,6*D*J
    segments=[(ll,rr,vals(ll),vals(rr),0)]
    count,depth,margin=0,0,R
    while segments:
        l,r,(x,b,q,p,w),(X,b1,q1,p1,w1),j=segments.pop()
        v=min(R+b+19*q+29*p1-X-1,x-w1-1-b1-1-19*(q1+1)-28*(p+1))
        if v>0:
            margin=min(margin,v);count+=1;depth=max(j,depth);continue
        k=(l+r)//2
        assert l<k<r and j<=48
        yk=vals(k)
        segments.extend(((l,k,(x,b,q,p,w),yk,j+1),(k,r,yk,(X,b1,q1,p1,w1),j+1)))
    print('positive external intervals, maximum depth, lower bound in units 1/10^12',count,depth,margin)
    print('PASS n>=49')
if __name__=='__main__':certify()
