"""Fresh exact table decoder for 189. Takes [doc,axes] only.
No generator, search or archived verifier imported. Stops 6,7,8, all prefix
multiplicities, simultaneous minima, unconditional observables, prices, betas."""
from pathlib import Path
import math,itertools,os,sys,json,platform,gzip
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
if not __debug__:raise SystemExit('use python3 -IBS')
root=Path(__file__).resolve().parents[2]
A=tuple(range(5));I=A[1:]
words=lambda n:list(itertools.combinations_with_replacement(A,n))
Y=words(5);V=words(4);idx={v:i for i,v in enumerate(Y)}
cv={(v,c):idx[tuple(sorted((*v,c)))]for v in V for c in A}
K={1:44,2:33,3:26,4:20}
U=lambda i:tuple(j for j in A if i!=j)
def unique(pairs):
    assert len(dict(pairs))==len(pairs)
    return dict(pairs)
def load(p):
    data=p.read_bytes()
    if data[:2]==b'\x1f\x8b':data=gzip.decompress(data)
    print('input',p.name,len(data),sha256(data).hexdigest())
    return json.loads(data,object_pairs_hook=unique)
@lru_cache(None)
def target(old):
    # DP for unordered sampling without replacement from distinct positions.
    counts=Counter({():1})
    for h in old:
        counts.update({w+(h,):m for w,m in counts.items() if len(w)<5})
    part=Counter({w:m for w,m in counts.items()if len(w)==4})
    base=Counter({idx[w]:m for w,m in counts.items()if len(w)==5})
    # For each of five possible final inputs, compute the whole desired law.
    all_laws=[base+Counter({cv[v,c]:n for v,n in part.items()})for c in A]
    den=math.comb(len(old)+1,5)
    assert all(sum(x.values())==den for x in all_laws)
    # Minimum read criterion forces the largest possible common skip.
    shared=all_laws[0]
    for r in all_laws[1:]:shared=shared&r
    by=[t-shared for t in all_laws]
    best=sum(min(by[c][cv[v,c]]for c in A)for v in part)
    return {(-1,y):t for y,t in shared.items()}|{(c,y):m for c,t in enumerate(by)for y,m in t.items()},den,best
def desired(six,read6,read7):
    # Units of 1/2016. Tuple = value on (p_i=1,q_j=1).
    if len(set(six))==5:
        r=next(g for g in A if six.count(g)==2)
        b=(136 if not read7 else 24) if r==0 else (64 if read6 in (r,0)else 32) if read7==r else 0
        return [b]*16
    if len(set(six))==4 and six.count(0)>=2:
        i=next(v for v in I if v not in six)
        return [six.count(0)*(8*(p==i)+(16+2*(q==i)if read7==0 else 7 if read7==i else 8)) for p in I for q in I]
    return [0]*16
def transitions(row,read=False):
    for c in (-1,*A):
        cell=row[('next_'if read else '')+('skip'if c==-1 else 'read')]
        yield c,(cell if c==-1 else cell[c])
def mul(p,cols):
    out={}
    for s,w in p.items():
        for k,r in cols[s].items():out[k]=out.get(k,0)+w*r
    return {k:x for k,x in out.items()if x}
def check(data,*,Y12=Q(27,8),T=Q(1,12)):
    doc,profiles=data
    assert doc['k']==5 and set(doc)=={'layers','k'}
    assert list(map(len,doc['layers']))==[126,179,189]
    old=load(root/'exact/data/machine179.json')
    assert old['layers'][0]==doc['layers'][0]
    raw={}
    den=1
    for level,rs in enumerate(doc['layers']):
        for s,row in enumerate(rs):
            assert set(row)==({'skip','read'}if level==2 else {'skip','read','next_skip','next_read'})
            assert len(row['read'])==5 and (level==2 or len(row['next_read'])==5)
            for trans in range(1+(level!=2)):
                for c,d in transitions(row,trans):
                    lim=126 if not trans else len(doc['layers'][level+1])
                    for j,v in d.items():
                        k=int(j)
                        assert j==str(k)and 0<=k<lim and (trans or c==-1 or c in Y[k])
                        value=Q(v)
                        assert 0<value<=1
                        raw[level,s,trans,c,k]=value
                        den=math.lcm(den,value.denominator)
    axes={}
    for lev,l,c,y,*seq in profiles:
        assert lev==1 and (2,l,0,c,y)in raw and (l,c,y)not in axes
        v=tuple(map(Q,seq))
        assert len(v)==8 and any(v)and sum(v[:4])==sum(v[4:])==0
        den=math.lcm(den,*(x.denominator for x in v))
        axes[l,c,y]=v
    def times(v):return v.numerator*(den//v.denominator)
    law=[[{} for _ in layer]for layer in doc['layers']]
    mat=[[[{}for _ in layer]for b in A]for layer in doc['layers'][:2]]
    for (lev,l,tr,c,y),x in raw.items():
        if tr:
            for b in A if c<0 else [c]:mat[lev][b][l][y]=mat[lev][b][l].get(y,0)+times(x)
        else:law[lev][l][c,y]=times(x)
    for level in range(2):
        for s,row in enumerate(doc['layers'][level]):
            for (c,events),(b,links)in zip(transitions(row),transitions(row,1),strict=True):
                assert b==c and sum(map(Q,links.values()))==sum(map(Q,events.values()))
            for c in A:assert sum(mat[level][c][s].values())==den
    dirs=[[{}for _ in range(189)]for _ in range(8)]
    for (l,c,y),v in axes.items():
        for u,w in enumerate(v):
            if w:dirs[u][l][c,y]=times(w)
    moving=[{},{}]
    signed={}
    costs={}
    prep=[]
    for level,src in enumerate(law):
        block=[]
        for l,row in enumerate(src):
            pset={(c,y):[m]*16 for (c,y),m in row.items()}
            if level==2:
                for k,nums in pset.items():
                    v=[w[l].get(k,0)for w in dirs]
                    for cell,(a,b)in enumerate(itertools.product(range(4),range(4,8))):nums[cell]+=v[a]+v[b]
                    assert min(nums)>=0
            outputs={k for c,k in pset}
            for c in A:
                totals=list(map(sum,zip(*(seq for (a,y),seq in pset.items()if a in (-1,c)))))
                assert totals==[den]*16
            # A common zero in the read part witnesses each genuine skip.
            for y in outputs:
                assert any((c,y)not in row for c in A)
            value=[0]*16
            for v in V:
                if not all((c,cv[v,c])in pset for c in A):continue
                seqs=[pset[c,cv[v,c]]for c in A]
                low=list(map(min,zip(*seqs)))
                assert low in seqs
                if level==2 and max(low):costs[l,v]=low
                value=[x+y for x,y in zip(value,low)]
            block.append(value)
            if level!=2:continue
            for c in A:
                for family in [0,1]:
                    obs={(c,y,h):d[l].get((c,y),0)+d[l].get((-1,y),0)
                         for h,d in enumerate(dirs[4*family:4*family+4])for y in outputs}
                    for key,x in obs.items():
                        if x:signed[l,family,key]=Q(x,den)
                    dist=Q(max(sum(abs(obs[c,y,h]-obs[c,y,k])for y in outputs)
                               for h,k in itertools.combinations(range(4),2)),2*den)
                    if dist:moving[family][l]=max(dist,moving[family].get(l,0))
        prep.append(block)
    P,G=moving
    assert set(P)=={166,169,170,171,173,174,175,176,179,180,181,184,185,186}
    assert set(G)=={167,168,172,173,177,178,182,183}
    assert set(P)&set(G)=={173} and len(P|G)==21
    lp=max(P.values());lq=max(G.values())
    assert max(P.get(l,0)+G.get(l,0)for l in P|G)==lp
    print('PASS 13230 preparation slots, common minima, price 14+8-1=21, L=Lp',lp,'Lq',lq,'scale',den)
    # D labels, H branches, centres and actual U-preparations.
    def branch(s,b,scale):
        r=dict(transitions(doc['layers'][1][s],True))[b]
        return {int(l):scale*Q(w)for l,w in r.items()}
    def coeff(l,v):return [Q(x,den)for x in costs.get((l,v),[0]*16)]
    def total(br,v):
        seqs=[[t*u for t in coeff(l,v)]for l,u in br.items()]
        return list(map(sum,zip(*seqs)))
    weights={}
    centres={};betas=[];variations=set()
    for i,k in K.items():
        lab=165+5*i
        c=branch(k,0,Q(123,2))
        h=branch(k+1,-1,Q(69))
        m=c[lab];weights[lab]=m
        if i==2:weights[186]=c[186];assert c[186]==h[186]
        t=total(branch(k+1,i,Q(69)),U(i))
        assert set(t)=={[2,T,0,0][i-1]}
        beta={m*x-y for x,y in zip(coeff(lab,U(i)),t)}
        assert len(beta)==1
        betas.append(beta.pop())
        for s in I:
            if i==s:continue
            assert branch(k+1,s,69)[lab]==m
            if len(set(total(h,(0,0,*(b for b in I if b not in (i,s))))))!=1:variations.add((i,s))
            row=branch(k+2,s,Q(45,2))
            y=list(map(sum,zip(*(total(row,tuple(sorted((0,s,s,b))))for b in I if b not in (i,s)))))
            assert len(set(y))==1
            centres[i,s]=y[0]
    assert {q for q,w in centres.items()if not w}==({(1,3),(1,4)}|({(1,2)} if not Y12 else set()))
    assert centres[1,2]==Y12
    assert betas[0]==-2 and betas[2:]==[Q(47,8)]*2
    assert variations=={(2,1),(2,3),(2,4)}
    print('PASS beta',*betas,'Y12',centres[1,2],'Y13=Y14=0, H2 only')
    # Exact output and minimum-read checks including every affine coefficient.
    totals=[0]*16;peak=0;counts=[0]*3
    reachable=[set(),set(),set()]
    def test(level,old,mu,multiplicity,expect=None):
        nonlocal peak
        represent,denom,best=target(old)
        actual=mul(mu,law[level]);scale=den**(level+1)
        assert actual.keys()==represent.keys()
        assert all(m*denom==represent[k]*scale for k,m in actual.items())
        counts[level]+=5*multiplicity;reachable[level].update(mu)
        if level==0:return
        if level==2:assert all(not mul(mu,d) for d in dirs)
        # Compare prefix optimum with the mass prepared across labels.
        for h in range(16 if level==2 else 1):
            settled=sum(m*prep[level][s][h]for s,m in mu.items())
            if level==1:assert settled*denom==best*scale
            else:
                x=expect[h]
                assert (best*scale-denom*settled)*2016==x*denom*scale
                totals[h]+=x*multiplicity
                peak=max(x,peak)
    for j,w in enumerate(Y):
        mult=math.factorial(5)//math.prod(math.factorial(k)for k in Counter(w).values())
        test(0,w,{j:1},mult)
        for a in A:
            old=tuple(sorted((*w,a)))
            mu=mat[0][a][j]
            test(1,old,mu,mult)
            for b in A:
                test(2,tuple(sorted((*old,b))),mul(mu,mat[1][b]),mult,desired(old,a,b))
    assert list(map(len,reachable))==[126,179,189]
    assert counts==[5**h for h in (6,7,8)]
    assert {Q(x,2016*5**7)for x in totals}=={Q(48,15625)}and Q(peak,2016)==Q(17,252)
    print('PASS all words by multiplicity',counts,'reachable 126 179 189, 630 zero losses at 7, 3150 x 16 deficits at 8, mean 48/15625, max 17/252',flush=True)
    return weights,P,G,signed
if __name__=='__main__':
    print(platform.platform(),sys.version,'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
    for arg in sys.argv[1:]:
        if not arg.startswith('--'):check(load(Path(arg)),Y12=0 if '--two'in sys.argv else Q(27,8),T=0 if '--T0'in sys.argv else Q(1,12))
