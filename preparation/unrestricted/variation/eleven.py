"""Cost ten needs at most eleven points. Exact exclusion of a local minimum.

A shortest cover of the four triples by violated rows minimizes, second,
its union of directions and, third, its total support size. No single swap
can improve either number. The projected rows are checked separately.
"""
from pathlib import Path
import runpy,sys,hashlib,lzma,json
from collections import Counter
if not __debug__:raise SystemExit('enable assertions')
home=Path(__file__).resolve().parent
env=runpy.run_path(str(home/'scan.py'))
engine,ineq,permutes,sets,mask,I,E=(env[k] for k in ('feasible','inequalities','perm','sets','mask','I','E'))
def bits(j):
    while j:
        a=j&-j
        yield a.bit_length()-1
        j^=a
def bitset(js):return sum(1<<j for j in js)
def union(v):
    x=0
    for z in v:x|=z
    return x
def domain():
    # Coordinates are homogenized to (lambda, u1..4, w1..4, v12..34).
    # All are nonnegative. lambda >= 1. Domain assumes sum u <= 2.
    D=[{0:2,1:-1,2:-1,3:-1,4:-1}]
    for k,(i,j) in enumerate(E,9):
        D.append({k:1,i:-1,j:-1})
        for a,b in (env['rest'](i,j),env['rest'](i,j)[::-1]):
            D.append({a+4:1,k:-1,b:-1})
    for i in I:
        D.append({i+4:2,**{j:-1 for j,f in enumerate(E,9) if i not in f}})
    return [(-1,{0:1})]+[(0,v)for v in D]
def certify(rows,proof):
    assert isinstance(proof,list) and proof
    s=0
    c=[0]*15
    for j,w in proof:
        assert type(j)==type(w)==int and 0<=j<len(rows) and w>0
        b,v=rows[j]
        s+=w*b
        for k,r in v.items():c[k]+=w*r
    assert s<0 and max(c)<=0
def prove(h,proofs,source):
    hit=ineq(3)
    allrows=sorted(hit)
    C=[f for f in allrows if hit[f].bit_count()<=5-h]
    index={r:i for i,r in enumerate(C)}
    cover=[hit[f]for f in C]
    S=[mask(f)for f in C]
    choices=[[j for j,v in enumerate(cover) if v>>i&1]for i in range(4)]
    sym=[]
    for tr,fn in permutes:
        assert all(fn(f) in hit and hit[fn(f)]==bitset(sets(3).index(tr(sets(3)[i]))
                                                          for i in bits(hit[f])) for f in allrows)
        sym.append([index[fn(f)]for f in C])
    def coeff(f,s=1):return {j:s*t for j,t in enumerate(f)if t}
    common=domain()+[(0,coeff(f)) for f in allrows if f not in index]
    pos=[(0,coeff(f))for f in C]
    neg=[(-1,coeff(f,-1))for f in C]
    seen=set()
    memo={}
    cache={}
    stats=Counter()
    def leaf(A,t):
        canonical=min(tuple(sorted(T[j] for j in A))for T in sym)
        if canonical in seen:return
        seen.add(canonical)
        yes=0
        for j in A:
            R=[i for i in A if i!=j]
            missing=15^union(cover[i] for i in R)
            assert missing
            rest=union(S[i] for i in R)
            pair=t,S[j].bit_count()
            key=(missing,rest,pair)
            if key not in memo:
                opts=choices[next(bits(missing))]
                memo[key]=bitset(i for i in opts if not missing&~cover[i] and
                    ((rest|S[i]).bit_count(),S[i].bit_count())<pair)
            yes|=memo[key]
        given=bitset(A)
        q=given
        while q:
            if any(not extra&~yes for extra in cache.get(q,())):
                stats['cached']+=1
                return
            q=(q-1)&given
        Y=list(bits(yes))
        rows=common+[neg[j] for j in A]+[pos[j] for j in Y]
        if source is not None:
            proof=next(source)
        else:
            x,y=engine(15,rows)
            assert x is None,(h,A,t,x)
            proof=[[j,k] for j,k in sorted(y.items())]
        certify(rows,proof)
        stats['proofs']+=1
        proofs.append(proof)
        assert len(proof)==len(dict(proof))
        k=len(common);l=k+len(A)
        front=[A[j-k] for j,_ in proof if k<=j<l]
        back=[Y[j-l] for j,_ in proof if j>=l]
        assert front
        if len(front)<h:
            for T in sym:
                cache.setdefault(bitset(T[i]for i in front),set()).add(bitset(T[i]for i in back))
    first=set()
    def step(A,B,D):
        k=len(A)
        if B==15:
            if k==h and D.bit_count()>=12:leaf(A,D.bit_count())
            return
        if k==h or k+(15^B).bit_count()<h:return
        i=next(bits(15^B))
        for j in choices[i]:
            if k==0:
                if j in first:continue
                first.update(T[j] for T in sym if cover[T[j]]&1)
            M=B|cover[j]
            if k+1==h and M!=15:continue
            R=D|S[j]
            if k+1==h and R.bit_count()<12:continue
            if h!=4 and any(union(cover[i] for i in (*A,j) if i!=r)==M for r in A):continue
            step((*A,j),M,R)
    step((),0,0)
    assert stats['proofs']+stats['cached']==len(seen)
    print('PASS shortest',h,'classes',len(seen),'proofs',stats['proofs'],'reused',stats['cached'],flush=True)
def main():
    out=home/'eleven.json.xz'
    assert sys.argv[1:] in ([],['--solve'],['--write'])
    source=None if sys.argv[1:] else iter(json.loads(lzma.decompress(out.read_bytes())))
    proofs=[]
    for h in range(1,5):prove(h,proofs,source)
    if source is not None:assert list(source)==[]
    raw=json.dumps(proofs,separators=(',',':')).encode('ascii')
    if sys.argv[1:]==['--write']:
        with out.open('xb') as f:f.write(lzma.compress(raw,preset=6))
    print('PASS cost 10, eleven suffice, proofs',len(proofs),hashlib.sha256(raw).hexdigest())
if __name__=='__main__':main()
