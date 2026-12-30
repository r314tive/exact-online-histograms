from math import sqrt
K=2+2*sqrt(2)
def goal(r,d,e,k=0):
    h=(22-r-k)/4
    L=60-h
    C=60-k
    J=C+L+r
    T=134+h+k
    x=C/2+d+e/2
    y=(L+r)/2-d+e/2
    B1=C+L+6+sqrt(C*(C+12-x))+sqrt(L*(L-y))
    B2=J+sqrt(J*(J-x-y))
    B4=sqrt(x*C)+sqrt(y*(L+r))
    return (K*T+2*min(B1,B2)+2*B4+48)/(278+r),B1-B2
def maxr(d,e,k=0):
    lo,hi=0,12
    for _ in range(45):
        mi=(lo+hi)/2
        if goal(mi,d,e,k)[1]>0:lo=mi
        else:hi=mi
    return goal(lo,d,e,k)[0],lo,d,e
if __name__=='__main__':
    print(maxr(0,0))
    def seek(k):
        _,_,d,e=maxr(0,0,k)
        for t in (0.25,0.05,0.01,.002,.0005,.0001,.00002,.000004,.000001):
            ans=max(maxr(d+i*t,e+j*t,k)for i in range(-9,10)for j in range(-9,10))
            _,_,d,e=ans
        print('k',k,*ans)
    for k in (0,1,2.1):seek(k)
