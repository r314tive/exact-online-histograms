from fractions import Fraction as Q
import itertools, os
assert os.nice(0)>=15
J=(1,3,4)
I=(1,2,3,4)
UV=[{k:Q(j==k)for k in I}for j in I]
def pars(r):
    h=Q(76-4*r,15)
    k=Q(26+r,15)
    return h,k,60-k,60-h,120-h-k+r,134+h+k
def points():
    for q,r in itertools.product(UV,[Q(0),Q(12)]):
        h,k,C,L,M,T=pars(r)
        l1=C+12*q[3]
        l2=L+12*q[4]
        for a,b in sorted({(x,y)for x in [Q(),l1,M-l2,M]for y in [Q(),l2,M-l1,M]if 0<=x<=l1 and 0<=y<=l2 and x+y<=M and sum([x in (0,l1),y in (0,l2),x+y==M])>=2}):
            for t in (Q(0),Q(1)):
                yield q,r,a,b,t
def assign(q,r,a,b,t,s13=4,base=(28,28,28),offset=(-20,0,20)):
    h,k,C,L,M,T=pars(r)
    u={(2,1):60*(1-t)+(h+k)*t,(2,3):k+a,(2,4):h+b}
    s={(2,1):108-(108-M/2)*t-(a+b)/2,(2,3):108-(108-3*h-M/2)*t-(a+b)/2,(2,4):3*k+(108-3*k)*t}
    for i,w,x in zip(J,base,offset,strict=True):
        u[i,2]=w+8*q[2]+x*t
        s[i,2]=108-s[2,i]
        for j in J:
            if j!=i:u[i,j]=42+12*q[j]-u[2,j]/2
    s[1,3]=s13
    s[1,4]=182-s13-s[1,2]-sum(u[1,j]for j in [2,3,4])
    s[3,4]=180+s13-s[3,2]-sum(u[3,j]for j in [1,2,4])
    for (i,j),v in list(s.items()):s[j,i]=108-v
    return u,s
if __name__=='__main__':
    for r0 in (0,12):
        print('r=',r0,'count',sum(r==r0 for q,r,*rest in points()))
        for i,j in [(1,4),(3,4),(4,1),(4,3)]:
            v=[(assign(q,r,a,b,t,s13=0)[1][i,j],list(q.values()).index(1)+1,t,a,b) for q,r,a,b,t in points() if r==r0]
            print(i,j,'min',*min(v),'max',*max(v))
