"""Explicit checks of 190-label constructions. Reads only the local JSON via verify_subsets."""
from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('verify_subsets.py'))).items() if not k.startswith('_')})
def interpolate(h,weights):
    assert min(weights)>=0 and sum(weights)==1
    T,L,B=({} for _ in range(3))
    for j,x in zip(I,weights):
        if not x:continue
        for dst,src in zip((T,L,B),pts[h,j]):
            for k,v in src.items():add(dst.setdefault(k,{}),v,x)
    assert expand(T,L)==B
    return h,(T,L,B)
def stored(h,j):return h,pts[h,j]
def common_data(rows):
    Hs={h for h,z in rows}
    d={i for i in I if any(z[2][X[i]]!=rows[0][1][2][X[i]] for h,z in rows)}
    J=Hs-{1}
    c={(i,t):min(m(z[2],i,t) for h,z in rows) for i in I for t in E[i]}
    bad={i for i in I if any(h in J and h!=i and m(z[2],i,h)>c[i,h] for h,z in rows)}
    if 1 in Hs and J:bad.add(1)
    return Hs,J,d,c,bad
def variation(tabs):
    assert all(t.keys()==tabs[0].keys() for t in tabs)
    return {k for k in tabs[0] if any(t[k]!=tabs[0][k] for t in tabs)}
def init(T,L,B):
    delete={k for k in set(M.values())|set(Q.values()) if k!=Q[1]}
    gone=set().union(*(T[k] for k in delete))
    assert len(gone)==7
    # Keep Q1, all eight N/P, all four R and the 171 fixed common labels.
    return ({k:t for k,t in T.items() if k not in delete},{k:l for k,l in L.items() if k not in gone})
def finish(t,l,b,n=190):
    assert len(l)==n and sum(map(pure,l.values()))==n-30 and len(t)==1049
    assert all(min(w.values())>0 for w in t.values())
    assert all(mass(z)==1 for z in l.values())
    # All unmodified branches are already exact. Recompose every changed one.
    for a in list(M.values())+list(Q.values())+list(X.values()):
        z={}
        for k,r in t[a].items():add(z,l[k],r)
        assert z==b[a],(a,delta(z,b[a]))
    assert set(l)==set().union(*t.values())
def pack_M(t,l,B,i,id0,prepared):
    # 'prepared' uses 123 times the probability. Pack it with all of F(M_i).
    z=proj(B[M[i]])
    for j,n in prepared.items():
        assert 0<=n<=m(B,i,j)
        if n:z[E[i][j]]=n/123
    w=mass(z)
    l[id0]=scale(z,1/w)
    t[M[i]]={id0:w,**match_basis(delta(B[M[i]],z),l)}
    return {k:x for k,x in z.items() if k[0]<0}
def center_Q(t,l,B,h,packed,mid):
    w=residual(B,h,h)
    for i,z in packed.items():add(w,z,-tau)
    t[Q[h]]=match_basis(w,l)
    t[Q[h]][175+5*(h-1)]=3*r0/4
    for i,id0 in mid.items():
        if i!=h:t[Q[h]][id0]=tau*t[M[i]][id0]
def leaf_Q(t,l,B,i,h,id0):
    l[id0]=dummy(i,h)
    t[Q[i]]={id0:r0/4,175+5*(i-1):3*r0/4,**match_basis(residual(B,i,h),l)}
def mixed(rows):
    Hs,J,d,c,bad=common_data(rows)
    assert len(Hs)>=2
    j0=min(J)
    tabs=[]
    for h,(T,L,B) in rows:
        t,l=init(T,L,B)
        mid={i:('M',i) for i in I[1:]}
        packed={}
        if h!=1:mid[1]=('D',j0)
        for i,id0 in mid.items():
            w={} if i in bad else {j:m(B,i,j)-c[i,j] for j in E[i]}
            if h!=1 and i!=h:assert not w.get(h)
            packed[i]=pack_M(t,l,B,i,id0,w)
        for i in I[1:]:
            if i==h:continue
            id0=('D',h if i==j0 and h!=1 else i)
            leaf_Q(t,l,B,i,h,id0)
        if h==1:
            t[M[1]]={('D',i):m0 for i in I[1:]}
            t[M[1]].update(match_basis(delta(B[M[1]],proj(B[M[1]])),l))
        else:
            del packed[h]
            center_Q(t,l,B,h,packed,mid)
        finish(t,l,B)
        tabs.append(t)
    pred={X[i] for i in d}|{M[i] for i in bad}|{Q[i] for i in J}
    assert variation(tabs)==pred,(d,bad,J,variation(tabs))
    return len(d),len(bad),len(J)
def fixed(rows):
    Hs,J,d,c,bad=common_data(rows)
    assert len(Hs)==1
    h,=Hs
    leaves=set(I)-{h}
    active={j for j in leaves if any(m(z[2],j,h)>c[j,h] for g,z in rows)}
    k=len(active)
    assert k in (0,2,3) and active==bad if h!=1 else k in (0,2,3)
    eps=0
    if h!=1 and k==2:
        u,=leaves-active
        a,b=sorted(active)
        if (h,u)==(3,4):a,b=2,1
        x0=c[u,a]
        W=max(m(z[2],u,a) for g,z in rows)-x0
        D=max([F(0)]+[m(z[2],u,a)-x0-m(z[2],a,b) for g,z in rows])
        eps=int(any(0<m(z[2],u,a)-x0-m(z[2],a,b) and m(z[2],u,a)-x0<D for g,z in rows))
    tabs=[]
    common=[]
    for g,(T,L,B) in rows:
        if h==1:
            t,l=compressed(h,T,L,B)
            if k==2:
                u,=leaves-active
                tc={j:w.copy() for j,w in t.items()}
                lc=l.copy()
                extra={E[1][j]:m(B,1,j)/123 for j in active if m(B,1,j)}
                v={E[1][j]:B[X[1]].get(E[1][j],0) for j in active if B[X[1]].get(E[1][j],0)}
                key=('share',1,u)
                new=add(scale(lc[key],m0),extra)
                weight=mass(new)
                lc[key]=scale(new,1/weight)
                tc[M[1]][key]=weight
                tc[Q[u]][key]=tau*weight
                # Add a prepared response used both by X1 and Q_u.
                lc['new']=scale(v,1/mass(v))
                for a0,sub in [(M[1],extra),(Q[u],add(scale(extra,tau),v,F(1,4))),(X[1],v)]:
                    for idx,w in match_basis(sub,l).items():
                        tc[a0][idx]-=w
                        if not tc[a0][idx]:del tc[a0][idx]
                tc[Q[u]]['new']=mass(v)/4
                tc[X[1]]['new']=mass(v)
                for j in d-{1}:
                    lc['extra',j]=scale(B[X[j]],1/mass(B[X[j]]))
                    tc[X[j]]={('extra',j):mass(B[X[j]])}
                finish(tc,lc,B,n=190+len(d))
                common.append(tc)
        else:
            t,l=init(T,L,B)
            for i in I[1:]:
                if i!=h:leaf_Q(t,l,B,i,h,('D',i))
            mid={i:('M',i) for i in I}
            pack_M(t,l,B,h,mid[h],{j:m(B,h,j) for j in leaves})
            packed={}
            v={i:{} for i in leaves}
            if k==0:
                v={i:{j:m(B,i,j) for j in leaves-{i}} for i in leaves}
            elif k==2 and not eps:
                y=m(B,u,a)-x0
                z=D if m(B,a,b)<y else F(0)
                v[u]={a:y,b:W-y}
                v[a]={u:W-y+D,b:y-z}
                v[b]={u:y,a:W-y+z}
                if z:mid[a],mid[b]=mid[b],mid[a]
            for i in leaves:packed[i]=pack_M(t,l,B,i,mid[i],v[i])
            center_Q(t,l,B,h,packed,mid)
        finish(t,l,B)
        tabs.append(t)
    if common:assert not variation(common)
    count=len(d)+(int(k>0) if h==1 else k+eps)
    assert len(variation(tabs))==count,(h,d,active,eps,variation(tabs))
    return len(d),k,eps,count
def samples():
    mixed_counts=defaultdict(int)
    for u,v in combinations(pts,2):
        if u[0]!=v[0]:
            result=mixed([stored(*u),stored(*v)])
            mixed_counts[sum(result)]+=1
    print('PASS 96 two-vertex subsets with distinct centers, threshold histogram',dict(mixed_counts),flush=True)
    for size in (2,3,4):
        for hs in combinations(I,size):
            a=mixed([stored(h,j) for h in hs for j in I])
            print('PASS mixed p vertices',hs,'whole q corners, d, M, Q',a,flush=True)
    for h in I:
        print('PASS single h full',h,fixed([stored(h,j) for j in I]))
        for z in I:assert fixed([stored(h,z)])==(0,0,0,0)
    # Test all possible inactive centers by rational perturbation around the uniform q.
    counts=defaultdict(int)
    for h in I:
        points=[pts[h,j][2] for j in I]
        ref=[F(1,4)]*4
        seen=set()
        for vec in product(range(-6,7),repeat=3):
            p=(*vec,-sum(vec))
            if not any(p) or max(map(abs,p))>6:continue
            changes=tuple((i,j) for i,j in combinations(I,2) if sum(y*m(v,i,j) for y,v in zip(p,points)))
            if changes in seen:continue
            seen.add(changes)
            t=[a+F(b,24) for a,b in zip(ref,p)]
            counts[h,fixed([interpolate(h,ref),interpolate(h,t)])]+=1
    print('PASS fixed-center rational directions',dict(counts))
    for ts in [(0,1),(0,F(1,4),1),(0,F(1,2),1)]:
        rows=[interpolate(3,[0,0,F(t),1-F(t)]) for t in ts]
        out=fixed(rows)
        print('PASS h=3, q=(0,0,t,1-t)',tuple(map(str,ts)),'d,k,epsilon,b',out)
        assert out==(4,2,int(F(1,4) in ts),6+int(F(1,4) in ts))
if __name__=='__main__':samples()
