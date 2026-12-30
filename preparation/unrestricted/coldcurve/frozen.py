"""One frozen row, one quarter, two zero rows at free first price 8.
Derive a 191-label witness directly from uniform190, bypassing its CLI.
The only code dependency is our independent lawcheck.py in this directory.
"""
from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('lawcheck.py'))).items()if not k.startswith('__')})
def interval(bands,total):
    x={i:l for i,(l,u)in bands.items()}
    for j,(l,u)in bands.items():
        assert l<=u
        x[j]+=min(u-l,total-sum(x.values()))
    assert sum(x.values())==total and all(l<=x[j]<=u for j,(l,u)in bands.items())
    return x
def fixed(PP):
    lo={i:min(p[i-1] for p in PP) for i in I}
    amp={i:max(p[i-1]for p in PP)-lo[i] for i in I}
    D=1-sum(lo.values())
    h,=[i for i in I if not amp[i] and lo[i]+2*D<=1]
    t,=[i for i in I if amp[i]>Q(3,8)]
    J=rest(h);r=lo[h]
    band={i:(max(Q(),1-2*sum(lo[j]for j in rest(h,i))),min(Q(1),2*(r+lo[i])))for i in J}
    w=interval(band,1+2*r)
    out=[]
    for p in PP:
        X={};Y=Counter()
        for i in J:
            X[i,h]=X[h,i]=w[i]
            j,k=rest(h,i)
            X[j,k]=X[k,j]=1+w[i]-2*(r+p[i-1])
        for c in I:
            for i in rest(c):Y[i,c,c]=X[i,c]
            if c==h:continue
            u,v=rest(h,c)
            toward=interval({j:(max(Q(),w[j]-2*lo[j]),w[j])for j in (u,v)},2*r)
            for i,j in [(u,v),(v,u)]:
                Y[i,c,h]=toward[i]
                Y[h,c,i]=w[i]-toward[i]
                Y[i,c,j]=1-X[i,c]-toward[i]
        u,v=rest(h,t)
        # The lower end of the circulation may switch affine pieces.
        Y[t,h,u]=max(Q(),X[t,u]+w[u]-1,1-w[t]-X[t,v])
        for i,j,k in [(t,u,v),(u,v,t),(v,t,u)]:
            Y[j,h,i]=X[i,j]-Y[i,h,j]
            Y[j,h,k]=1-w[j]-Y[j,h,i]
        assert min(X.values())>=0 and max(X.values())<=1
        assert min(Y.values())>=0
        for i in I:
            assert sum(X[i,j]for j in rest(i))==1+2*p[i-1]
            for c in I:
                assert sum(Y[i,c,j]for j in rest(i))==int(c!=i)
                for j in rest(i):assert Y[i,c,j]+Y[j,c,i]==X[i,j]
        out.append(Y)
    same=[i for i in I if all(len({y[i,c,j]for y in out})==1 for j in rest(i)for c in I)]
    good=[i for i in I if all(sum(min(y[i,c,j]for y in out) for j in rest(i))>=Q(1,4)for c in rest(i))]
    assert same==[h] and set(good)=={h,t}
    return h,t,out
def center_of_arc(y,h):
    ar=list(permutations(I,2))
    rawmean={(i,j):sum(y[i,c,j]for c in I)/4 for i,j in ar}
    B={**rawmean,**{(i,j):sum(y[i,c,j]for c in rest(h))/3 for i,j in permutations(rest(h),2)}}
    v={i:Q(3,4)-sum(B[i,j]for j in rest(i))for i in rest(h)}
    assert sum(v.values())==0 and min(v.values())>=-Q(1,6) and max(v.values())<=Q(1,12)
    for i,j in permutations(rest(h),2):B[i,j]+=(v[i]-v[j])/3
    assert max(B.values())<=Q(3,4)
    for i,j in ar:
        assert B[i,j]+B[j,i]==y[i,j,j] and sum(B[i,r]for r in rest(i))==Q(3,4)
    return B,v
def change(pp,qq,y,h):
    B0,v=center_of_arc(y,h)
    ref=official(pp,qq)
    w=ref.copy()
    for i in I:
        for rev in [False,True]:
            shift=Counter()
            for j in rest(i):
                s,u=(j,i) if rev else (i,j)
                st={c:(pp[u-1]+int(c==u)*pp[s-1]if c!=s else Q())for c in I}
                old=V(i,j)
                shift[-2,old]=2*(sum(st.values())/4-B0[s,u])
                for c in I:shift[c,old]=2*(y[s,c,u]-st[c])
                shift[0,old]=sum(shift[c,old]for c in I)/4
            assert marginals(shift)==[0]*5 and prep(shift)==0
            for d,mass in ([(0,24)]if rev else [(3,45),(4,5)]):
                pos=tag(i)+d
                w[pos]=mix((1,ref[pos]),(Q(1,mass),shift))
                observed(w[pos])
    return w,v
# Independent exact check of the weighted changes relative to the star profiles.
def coeffs():
    res=[]
    for r in z:
        for v in r['next_read']:
            mu=Counter()
            for d in (r['next_skip'],v):
                for i,t in d.items():mu[int(i)]+=Q(t)
            assert sum(mu.values())==1
            for b in A:
                res.append([(x,(s,u))for s,x in mu.items()for u in (-1,b)if(s,u)in moving])
    assert len(res)==3150
    return res
history=coeffs()
def joint(row):
    x=Counter()
    for (c,v),b in row.items():
        for j in (A if c==-2 else (c,)):x[j,v]+=b
    return Counter({j:t for j,t in x.items()if t})
def audit_history(pq,L):
    ref=official(*pq)
    assert all(r in moving or all(l<170 for l in d)for r,d in T.items())
    d={r:mix((1,branch(T[r],L)),(-1,branch(T[r],ref)))for r in moving}
    assert all(prep(row)==0 for row in d.values())
    changes={r:joint(row)for r,row in d.items()}
    for parts in history:
        if parts:assert not mix(*((u,changes[r])for u,r in parts))
    return sum(bool(row)for row in changes.values())
def run(S):
    h,t,yy=fixed([p for p,q in S])
    laws=[]
    shape=None
    for (p,q),y in zip(S,yy,strict=True):
        w,v=change(p,q,y,h)
        assert shape is None or shape==v
        shape=v
        laws.append(w)
    diff=[audit_history(pq,v)for pq,v in zip(S,laws)]
    assert max(diff)>0
    out,changing=splitting(laws,(t,))
    qvar=nonconstant([q for p,q in S])
    assert len(out[0])+170==191 and len(changing)==8+8*qvar
    assert not any(tag(h)+d in changing for d in [0,3,4])
    ratio=check_tv(out,S,Q(16,27))
    return h,t,ratio,max(diff)
eps=Q(1,10**18)
cases=[[(u,(1-u)/2,(1-u)/2,Q())for u in [Q(),Q(1,4),Q(1,2)]],
       [point(2,5,7,2),point(9,1,4,2)],
       [point(2,7,6,1),point(9,3,3,1),point(5,4,6,1),point(3,7,5,1)],
       [point(0,1,1,0),(Q(3,8)+eps,Q(1,4),Q(3,8)-eps,Q())]]
met=Counter();total=0
for n,PP in enumerate(cases,1):
    for order in [(0,1,2,3),(3,2,1,0),(2,0,3,1),(1,3,0,2)]:
        P0=[tuple(p[j]for j in order)for p in PP]
        for qvar in [False,True]:
            S=[(p,unit(k+1) if qvar else bar)for k,p in enumerate(P0)]
            h,t,ratio,branches=run(S)
            print('PASS case',n,'h',h,'t',t,'width',191,'price',8+8*qvar,'max ratio',ratio,'different joint branches up to',branches)
            met[8+8*qvar]+=1;total+=len(S)
print('PASS',sum(met.values()),'families',dict(met),'profiles',total,'history groups with multiplicity',3150*total)
