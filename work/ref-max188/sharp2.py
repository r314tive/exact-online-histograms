"""Sharp rational quadratic with central vertex e2, directions e3 and e4.
All raw S, P, F on three entire rays are verified by quadratic interval tests.
The normalized observations are differentiated exactly at all simplex vertices.
"""
from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('strong.py'))).items()if not k.startswith('__')})
r=Q('4.8734951')
k=Q()
K=Q('4.82842712474')
w=278+r
h,v,C,L,M,T0=params(r,k)
D=C+L
from math import isqrt
def floorroot(y):
    d0=10**14
    u0=Q(isqrt(int(d0*d0*y)),d0)
    assert u0**2<=y<(u0+Q(1,d0))**2
    return u0
X0=Q('60.0794344')
A3=min(M+floorroot(M*(M-X0)),D+6+floorroot((D+12)*(D-X0)))
A4=floorroot(X0*M)
x0=((C+12)*X0-12*L)/(D+12)
y0=X0-x0
assert x0*M/X0<=C and y0*M/X0<=L+12 and M==D+r and M+T0==254+r
def residual2(q,H,G):
    a,b,c,d=[q[i]for i in letters]
    x=(1-b+a)/2
    return {(1,2):1-b-a/2, (1,3):1-c, (1,4):1-d-a/2,
            (2,1):1-H, (2,3):G, (2,4):H-G,
            (3,1):Q(1,2)+H-G+d-a/2-x, (3,2):x, (3,4):1-d-H+G+a/2,
            (4,1):Q(1,2)-3*a/2+G-d+x, (4,2):1-b+a/2-x, (4,3):1-c-G}
def modes(q,z):
    if z==1:
        t=(1+q[3]-q[4])/2
        return t,C*t/2,L*t/2,t+q[1]/2,q[2]/2
    s=1-q[2]
    X=z-(z+1)*s
    t=(1+(q[3]-q[4])*X)/2
    U3=X0*(s-2)+2*A3*(1-s)
    U4=X0*(s-2)-2*A4*(1-s)+s*M
    a=x0+q[3]*((C+12)*U3+12*L)/(D+12)+q[4]*x0*U4/X0
    b=X0+q[3]*U3+q[4]*U4-a
    H=t+q[1]/2
    G=(1-q[1]-q[3]-q[4]*X)/2
    return t,a,b,H,G
def derivative(z,i,K0):
    u,v=UV[z-1],UV[i-1]
    m={k:(u[k]+v[k])/2 for k in letters}
    return tuple(4*b-3*a-c for a,b,c in zip(modes(u,K0),modes(m,K0),modes(v,K0),strict=True))
def transfer(z,i,j,K0):
    return tuple(a-b for a,b in zip(derivative(z,i,K0),derivative(z,j,K0),strict=True))
def evalrow(P,q,params):
    ans={}
    for l in weights:
        row=Counter()
        for i in letters:
            row.update({v:q[i]*y for v,y in P[i-1][l].items()})
        for i,x in enumerate(params,4):
            row.update({v:x*y for v,y in sub(P[i][l],P[0][l]).items()})
        ans[l]=row
    return ans
def nonnegative(x,m,y):
    # Bernstein coefficients x,b,y in degree 2.
    b=2*m-(x+y)/2
    assert min(x,y)>=0 and (b>=0 or b*b<=x*y),(x,m,y,b)
def certified(K0):
    target=(((T0+12)*K0+2*(A3+A4)) if K0!=1 else T0+(C+L)/2+12)/w
    print('K',K0,'r',r,'x0',x0,'y0',y0,'target',target,float(target))
    cols=columns(r,k)
    support=defaultdict(set)
    tests=0
    for j in (1,3,4):
        grid=[]
        for s in (Q(),Q(1,2),Q(1)):
            q={i:s*(i==j)+(1-s)*(i==2)for i in letters}
            par=modes(q,K0)
            rows=evalrow(cols,q,par)
            t,a,b,H,G=par
            vals={'t':t,'t1':1-t,'a':a,'a1':C+12*q[3]-a,'b':b,'b1':L+12*q[4]-b,'sum':M-a-b}
            f=residual2(q,H,G)
            for i,j0 in permutations(letters,2):
                vals['E',i,j0]=f[i,j0]
                vals['G',i,j0]=1-q[j0]-f[i,j0]
            for l,row in rows.items():
                m=w if l==172 else weights[l]
                for c in A0:assert sum(obs(row,c).values())==m
                for (u,y),a0 in row.items():
                    vals[l,u,y]=a0
                    if a0 and u>=0:support[l,y].add(u)
            grid.append(vals)
        for key in set().union(*grid):
            nonnegative(*(v.get(key,Q())for v in grid));tests+=1
    assert all(len(s)<5 for s in support.values())
    print('quadratic tests',tests,'support groups',len(support))
    deriv={(z,i,j):transfer(z,i,j,K0) for z in letters for i,j in combinations(letters,2)}
    hits=[]
    for l in weights:
        best=Q()
        scale0=(w if l==172 else weights[l])
        for c in A0:
            rows=[obs(col[l],c)for col in cols]
            changes=[sub(row,rows[0]) for row in rows[4:9]]
            for (z,i,j),values in deriv.items():
                chord=sub(rows[i-1],rows[j-1])
                for row,x in zip(changes,values,strict=True):
                    chord.update({y:x*a for y,a in row.items()})
                g=tv(chord)/scale0
                best=max(best,g)
                if (l,c,z,i,j)==(172,0,2,3,4):
                    desired=sum(chord[y]for y in ('00003','00004','00013'))/scale0
                    assert desired==g==target,(desired,g,target)
                if g==target:hits.append((l,c,z,i,j))
        if l==168:assert best+Q(7,270)<target
        assert 0<best<=target
        print(l,best,float(best))
    print('equalities',hits)
    return target
if __name__=='__main__':
    print(platform.platform(),platform.machine(),sys.version,os.nice(0),hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    # strong.py verifies the same first two layers, p coefficients and all
    # raw parts except the new residual, which is handled here.
    changes.__globals__['residual']=residual2
    arrivals()
    print('X A3 A4',X0,A3,A4)
    new=certified(K)
    assert Q('4.6235946')<new<Q('4.6235947')
    base=certified(Q(1))
    assert base<Q(139,145)
    print('PASS CPU seconds',time.process_time())
