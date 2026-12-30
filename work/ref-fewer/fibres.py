exec(open('kernel.py').read().split("if __name__")[0])
def fibre(p,j):
    t=P.index(p)
    K=ker([E[i]for i in S if i!=t])
    h2=next(k for k in K if times([E[t]],k)[0])
    F=times(E,h2)
    res={}
    for q in product([-1,0,1],repeat=2):
        def fn(c):
            return P.index(q[:j]+(c,)+q[j:])
        def line(L):
            v0=L[fn(0)]
            v1=Q(L[fn(1)]-L[fn(-1)],2)
            v2=Q(L[fn(1)]+L[fn(-1)],2)-v0
            return list(map(int,(v0,v1,v2)))
        def div(f,roots):
            f=list(f)
            for a in roots:
                y=0
                for i in reversed(range(len(f))):
                    z=f[i]+y*a
                    f[i]=y
                    y=z
                assert y==0
                f.pop()
            return f
        roots=[c for c in (-1,0,1) if fn(c) in S and fn(c)!=t]
        res[letter(q)]=roots,div(line(H),roots),div(line(F),roots),div([0,-1,0,1],roots)
    return res
if __name__=='__main__':
    for p in D0:
        for j in range(3):
            data=fibre(p,j)
            print(letter(p),'xyz'[j], [(q,r,h,f)for q,(r,h,f,g)in data.items() if len(r)<=1])
