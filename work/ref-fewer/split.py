exec(open('kernel.py').read().split("if __name__")[0])
def derivative(f): return [v*i for i,v in enumerate(f)][1:]
def poly(v,x):
    w=0
    for u in v[::-1]:w=w*x+u
    return w
def trim(f):
    while f and f[-1]==0:f.pop()
    return f
def quotient(f,d):
    f=list(f)
    c=f.pop();g=[c]
    for v in reversed(f):c=c*d+v;g.append(c)
    assert c==0
    return g[-2::-1]
def rem(f,g):
    f=list(f)
    y=abs(g[-1]);s=1 if g[-1]>0 else -1
    while f and len(f)>=len(g):
        x=f[-1]*s
        f=[t*y for t in f]
        for j,k in enumerate(reversed(g),1):f[-j]-=x*k
        trim(f)
    return prim(f)
def root_no(f):
    if not f:return 999
    if len(f)==1:return 0
    if len(f)==2:return 1
    if len(f)==3:
        t=f[1]**2-4*f[2]*f[0]
        return int(t>0)+int(t>=0)
    seq=[f,derivative(f)]
    while True:
        t=rem(seq[-2],seq[-1])
        if not t:break
        seq.append([-u for u in t])
    def changes(c):return sum(u*v<0 for u,v in zip(c,c[1:]))
    v=[s[-1] for s in seq]
    return changes([y*(-1)**len(s) for s,y in zip(seq,v)])-changes(v)
def resultant(u,v,w,B,r,s,t):
    # F=uz²+vz+w and G=Bz³+rz²+sz+t
    K=B*v-r*u
    L=s*u-B*w
    return K*w*(v*s-r*w)+2*u*K*w*t+u**3*t*t-K*v*v*t-u*v*t*L+w*L*L
def line(v):
    a,b,c=v
    assert (c+a)%2==0
    return [(c+a)//2-b,(c-a)//2,b]
def raw(p,j):
    t=P.index(p)
    K=ker([E[i]for i in S if i!=t])
    h2=next(k for k in K if times([E[t]],k)[0])
    def ev(x,y,z):
        q=(x,y,z)
        if j:q=q[-j:]+q[:-j]
        return evalh(q),sum(a*b for a,b in zip(evalm(q),h2))
    ans={}
    for x in (-1,0,1):
        nodes={y:[z for z in (-1,0,1) if ev(x,y,z)==(0,0)] for y in (-1,0,1)}
        v=[(*line(h),*line(f),y**3-y) for y in range(-4,6) for h,f in [zip(*(ev(x,y,z) for z in (-1,0,1)))]]
        ans[x]=nodes,v
    return ans
def basis():
    den=362880
    v=[den]
    for i in range(-4,6):
        yield v
        v=[(a-i*b)//(i+5) for a,b in zip([0]+v,v+[0])]
T=list(basis())
def interp(y):
    f=[0]*10
    for row in T:
        t=y[0]
        if t:
            for j,u in enumerate(row):f[j]+=t*u
        y=[u-v for u,v in zip(y[1:],y)]
    return trim(f)
def fvals(a,b,A,c,d,B,v):
    u,vv,w,r,s,t,y=v
    return (a*u+b*r,a*vv+b*s,a*w+b*t+A*y,B,c*u+d*r,c*vv+d*s-B,c*w+d*t)
def residual(nodes,V,p):
    vals=[resultant(*fvals(*p,v)) for v in V]
    f=interp(vals)
    k=len(f)-1 -sum(map(len,nodes.values()))
    if k<0 or k%2:return None
    if k>0 and any(x*f[-1]<0 for x in [*vals[:3],*vals[6:]]):return None
    for x,roots in nodes.items():
        while f and poly(f,x)==0:f=quotient(f,x)
    if root_no(f):return None
    return prim(f)
def residual_all(nodes,V,p):
    vals=[resultant(*fvals(*p,v)) for v in V];f=interp(vals)
    for x in nodes:
        while f and poly(f,x)==0:f=quotient(f,x)
    return prim(f)
def check(nodes,V,p,details=False):
    f=residual_all(nodes,V,p)
    if root_no(f):return False
    if details:print('resid',f,'roots',root_no(f))
    for x,Z in nodes.items():
        u,v,w,B,r,s,t=fvals(*p,V[x+4])
        F=trim([w,v,u]);G=trim([t,s,r,B])
        while F:F,G=rem(G,F),F
        for z in Z:
            assert poly(G,z)==0
            while G and poly(G,z)==0:G=quotient(G,z)
        if details:print(x,Z,'gcd residue',G)
        if root_no(G):return False
    return True
def good(raw,p):
    return all(check(*V,p)for V in raw.values())
