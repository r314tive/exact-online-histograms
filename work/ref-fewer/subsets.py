exec(open('axes.py').read().rsplit("if __name__",1)[0])
exec(open('split.py').read())
from random import Random
from time import perf_counter
def exceptional():
    return [m for n in range(15,8,-1) for m in reps(n) if not anyaxis(m)]
def pevalcoeff(k,j,x,y):
    def p(z):
        q=(x,y,z)
        if j:q=q[-j:]+q[:-j]
        return sum(a*b for a,b in zip(evalm(q),k))
    return line([p(z)for z in (-1,0,1)])
def buildraw(m):
    K=ker([E[S[i]]for i in bits(m)])
    tfs=[]
    for j in range(3):
        targets=[Q0[i][j:3]+Q0[i][:j]for i in bits(m)]
        vals=[]
        for x in (-1,0,1):
            N={y:[z for z in (-1,0,1) if (x,y,z)in targets] for y in (-1,0,1)}
            C=[[q for y in range(-4,6)for q in pevalcoeff(k,j,x,y)]for k in K]
            vals.append((N,C))
        tfs.append(vals)
    return K,tfs
def comb(K,c):
    out=[0]*len(K[0])
    for a,F in zip(c,K):
        if not a:continue
        if a==1:out=[x+y for x,y in zip(out,F)]
        elif a==-1:out=[x-y for x,y in zip(out,F)]
        else:out=[x+a*y for x,y in zip(out,F)]
    return out
gy=[i**3-i for i in range(-4,6)]
def test(N,C,A,a,B,b):
    f=comb(C,a);g=comb(C,b)
    lo=resultant(f[0],f[1],f[2]-60*A,B,g[0],g[1]-B,g[2])
    hi=resultant(f[-3],f[-2],f[-1]+120*A,B,g[-3],g[-2]-B,g[-1])
    if not lo or not hi:return False
    core=lambda i:resultant(f[3*i],f[3*i+1],f[3*i+2]+gy[i]*A,B,g[3*i],g[3*i+1]-B,g[3*i+2])
    if lo*core(2)<=0 or hi*core(6)<=0:return False
    vals=[lo,core(1),core(2),core(3),core(4),core(5),core(6),core(7),core(8),hi]
    r=interp(vals)
    if not r:return False
    for v in N:
        while r and poly(r,v)==0:r=quotient(r,v)
    if not r or len(r)%2==0 or r[-1]*hi<0 or root_no(r):return False
    for x,Z in N.items():
        i=(x+4)*3
        F=trim([f[i+2],f[i+1],f[i]]);G=trim([g[i+2],g[i+1]-B,g[i],B])
        while F:F,G=rem(G,F),F
        for z in Z:
            assert poly(G,z)==0
            while G and poly(G,z)==0:G=quotient(G,z)
        if root_no(G):return False
    return True
def pairtest(mtr,params):
    for k in range(3):
        if not test(*mtr[k],*params):
            if k:mtr[0],mtr[k]=mtr[k],mtr[0]
            return False
    return True
def seek(m,ntries,seed):
    K,tfs=buildraw(m);n=len(K)
    pre=[[b!=0 for b in times([E[S[i]]],k)]for i in bits(FULL^m)for k in K]
    D=[times(K,E[S[i]])for i in bits(FULL^m)]
    rnd=Random(m+seed)
    def draw(r=1):
        A=rnd.randint(1,r)
        C=[rnd.randint(-r,r)for i in range(n)]
        return A,C
    for count in range(ntries):
        r=rnd.choice([1,1,1,1,2,2,3])
        A,a=draw(r);B,b=draw(r)
        if any(not prodot(a,d) and not prodot(b,d) for d in D):continue
        for j in range(3):
            if pairtest(tfs[j],(A,a,B,b)):
                return count,j,A,comb(K,a),B,comb(K,b)
    return None
if __name__=='__main__':
    import sys,json
    t=perf_counter()
    cases=exceptional(); sol={}
    for path in sys.argv[4:]:sol.update(json.load(open(path)))
    with open(sys.argv[1],'x')as file:
        for i,m in enumerate(cases):
            if str(m) in sol:continue
            r=seek(m,int(sys.argv[2]),int(sys.argv[3]))
            print(i,m,'++ '+str(r[0]) if r else '-- '+missing(m),round(perf_counter()-t,3),flush=True)
            if r:sol[str(m)]=r
        json.dump(sol,file,separators=(',',':'))
    print('done',len(sol),len(cases))
