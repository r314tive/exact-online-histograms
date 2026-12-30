exec(open('subsets.py').read().rsplit("if __name__",1)[0])
import json
def reduced(K):
    vals={}
    for c in product(range(-4,5),repeat=len(K)):
        if not any(c):continue
        row=normalize(comb(K,c))
        vals[row]=sum(y*y for y in row)
    L=[]
    for row in sorted(vals,key=vals.get):
        if len(rref(L+[row])[1])<=len(L):continue
        L.append(row)
        if len(L)==len(K):break
    return L
def checked(m,coeffs):
    j,A,a,B,b=coeffs
    K,V0=buildraw(m)
    V=V0[j]
    return V
def dense_raw(m,K):
    vals=[]
    targets=[Q0[i][:3]for i in bits(m)]
    for x in (-1,0,1):
        N={y:[z for z in (-1,0,1) if (x,y,z)in targets]for y in (-1,0,1)}
        C=[[q for y in range(-4,6)for q in pevalcoeff(k,0,x,y)]for k in K]
        vals.append((N,C))
    return vals
def find(m,tries):
    K,_=buildraw(m)
    K=reduced(K)
    for k in K:print(spell(k),flush=True)
    tfs=dense_raw(m,K)
    D=[times(K,E[S[i]])for i in bits(FULL^m)]
    rnd=Random(395)
    def draw(r=1):
        return rnd.randint(1,r),[rnd.randint(-r,r)for i in range(len(K))]
    for count in range(tries):
        A,a=draw(rnd.choice([1,1,2,2,3,4,8]));B,b=draw(rnd.choice([1,1,2,2,3,4,8]))
        if any(not prodot(a,d) and not prodot(b,d) for d in D):continue
        if pairtest(tfs,(A,a,B,b)):
            return count,0,A,comb(K,a),B,comb(K,b)
if __name__=='__main__':
    m=65143
    r=find(m,1000000)
    print(r)
    if r:json.dump({str(m):r},open("short.json","x"))
