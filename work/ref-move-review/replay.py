"""Independent exact replay of ref-move.construct.build. No import of project verifiers.
Run with nice -n15 python3 -IBS ref-move-review/replay.py from unrestricted.
"""
from pathlib import Path
from fractions import Fraction as Q
import hashlib, gzip, json, os, sys, runpy, math, platform
from itertools import product, combinations, combinations_with_replacement
from functools import cache
from collections import Counter, defaultdict
assert __debug__ and os.nice(0)>=15
U=Path(__file__).resolve().parents[1]
src=U/'ref-move'
A=tuple(range(5))
C=(-1,)+A
V=tuple(combinations_with_replacement(A,4))
Y=tuple(combinations_with_replacement(A,5))
YI={y:j for j,y in enumerate(Y)}
e=tuple(tuple(Q(a==b)for a in range(4))for b in range(4))
add={(c,v):YI[tuple(sorted((*v,c)))]for c,v in product(A,V)}
old={(c,j):v for (c,v),j in add.items()}
labs=(167,168,172,173,177,178,182,183)
split=(7,13,137)
p_labs={166,168,169,170,171,174,175,176,179,180,181,184,185,186}
q_labs=set(labs)
def row(x):
    y={int(a):Q(b)for a,b in x.items()}
    assert len(x)==len(y) and all(t>0 for t in y.values())
    return y
def unpack(x):
    f={(c,j):t for c,u in zip(C,[x['skip'],*x['read']],strict=True)for j,t in row(u).items()}
    assert all(c<0 or (c,j)in old for c,j in f)
    totals=[sum(t for (a,j),t in f.items() if a in (-1,c)) for c in A]
    assert totals==[1]*5
    return f
def decorated(f,matcher=None,l=0):
    """Add exact minimum read in old-v coordinates and test one common minimizing input."""
    relevant={old[c,j] for c,j in f if c>=0}
    out=f.copy()
    for v in relevant:
        vals=[f.get((c,add[c,v]),0) for c in A]
        m=min(vals)
        if m:out[-2,v]=m
        if matcher is not None:
            allowed={c for c in A if vals[c]==m}
            matcher.setdefault((l,v),set(A)).intersection_update(allowed)
            assert matcher[l,v],(l,v)
    return out
def observed(f):
    return [{j:f.get((-1,j),0)+f.get((c,j),0)for a,j in f if a in (-1,c)} for c in A]
def tv(a,b):
    return sum(abs(a.get(j,0)-b.get(j,0))for j in a.keys()|b.keys())*Q(1,2)
def slope(a,b):
    return max(tv(x,y) for x,y in zip(a,b,strict=True))
def combine(ds,weight):
    ans=defaultdict(Q)
    for l,t in weight.items():
        for k,a in ds[l].items():ans[k]+=a*t
    return dict(ans)
def advance(ds,weights,c):
    out=defaultdict(Q)
    for l,t in weights.items():
        for branch in [ds[l]['next_skip'],ds[l]['next_read'][c]]:
            for j,a in row(branch).items():out[j]+=t*a
    assert sum(out.values())==1
    return dict(out)
def coefficient(agg,c):
    return sum(a for (b,j),a in agg.items() if b==c)
def precheck(layer,limit):
    found=set()
    for m in layer:
        f=unpack(m)
        for c,h in zip(C,[m['next_skip'],*m['next_read']],strict=True):
            z=row(h)
            assert coefficient(f,c)==sum(z.values())
            found.update(z)
    assert found==set(range(limit))
@cache
def target(w):
    """Uniform sample law plus maximal skip per prefix, derived from all position subsets."""
    t=math.comb(len(w)+1,5)
    ds=[]
    for c in A:
        raw=Counter(YI[tuple(sorted(a))]for a in combinations((*w,c),5))
        ds.append({j:Q(m,t)for j,m in raw.items()})
    skip={j:min(x.get(j,0) for x in ds)for j in set.intersection(*(set(x)for x in ds))}
    f={(-1,j):a for j,a in skip.items()}
    for c,x in enumerate(ds):
        f.update({(c,j):a-skip.get(j,0)for j,a in x.items()if a>skip.get(j,0)})
    return f,coefficient(decorated(f),-2)
def prescribed(w,a,b,i,j):
    m=Counter(w)
    if len(m)==5:
        r=next(k for k in m if m[k]==2)
        if r==0:return Q(136 if b==0 else 24,2016)
        if b==r:return Q(64 if a in (0,r)else 32,2016)
    if len(m)==4 and m[0]>=2:
        r=next(k for k in A if k not in m)
        v=16+2*(j+1==r)if b==0 else 7 if b==r else 8
        return Q(m[0]*(v+8*(i+1==r)),2016)
    return Q()
def base(n):
    path=src/('zero%d.json.gz'%n)
    doc,axis=json.loads(gzip.decompress(path.read_bytes()))
    l0,l1,l2=doc['layers']
    assert [len(t) for t in doc['layers']]==[126,179,n]
    assert l0==machine['layers'][0]
    precheck(l0,179);precheck(l1,n)
    f0=[unpack(z)for z in l0]
    f1=[decorated(unpack(z))for z in l1]
    core=[unpack(z)for z in l2]
    mods={}
    for t,l,c,j,*z in axis:
        assert t==1 and (c,j)in core[l]and (l,c,j)not in mods
        h=tuple(map(Q,z))
        assert len(h)==8 and sum(h[:4])==sum(h[4:])==0
        mods[l,c,j]=h
    common={};allsets={}; slopes={}
    for i,j in product(range(4),repeat=2):
        f=[r.copy() for r in core]
        for (l,c,y),h in mods.items():
            f[l][c,y]+=h[i]+h[4+j]
        for l,res in enumerate(f):
            assert min(res.values())>=0
            assert all(coefficient(res,-1)+coefficient(res,c)==1 for c in A)
            f[l]={k:t for k,t in res.items()if t}
        allsets[i,j]=[decorated(r,common,l)for l,r in enumerate(f)]
        slopes[i,j]=[observed(r) for r in f]
    sp={l:max(slope(slopes[i,0][l],slopes[j,0][l])for i,j in combinations(range(4),2))for l in range(n)}
    sq={l:max(slope(slopes[0,i][l],slopes[0,j][l])for i,j in combinations(range(4),2))for l in range(n)}
    assert {l for l,x in sp.items() if x}==p_labs
    assert {l for l,x in sq.items() if x}==q_labs
    assert max(sp.values())==sp[170]==Q(1,7)and max(sq.values())==Q(9,212)and sp[168]==Q(7,270)
    print('seed',n,'single minimizing input for all',len(V)*n,'old words including trivial ones, p=14, q=8, product=21')
    paths=[];area=Counter();peak=Counter(); totals=Counter()
    for l,w in enumerate(Y):
        wt=math.factorial(5)//math.prod(math.factorial(k) for k in Counter(w).values())
        assert f0[l]==target(w)[0]
        totals[6]+=5*wt
        for a in A:
            m=advance(l0,{l:1},a)
            six=tuple(sorted((*w,a)))
            dst=combine(f1,m)
            s7,full=target(six)
            assert {(c,j):x for (c,j),x in dst.items() if c!=-2}==s7 and coefficient(dst,-2)==full
            totals[7]+=5*wt
            for b in A:
                mu=advance(l1,m,b)
                seven=tuple(sorted((*six,b)))
                s8,full=target(seven)
                paths.append((m,b,mu))
                # Test every vertex where labels depend on p,q. Other laws are constant.
                varying=bool(mu.keys()&(p_labs|q_labs))
                for i,j in (allsets.keys() if varying else [(0,0)]):
                    agg=combine(allsets[i,j],mu)
                    assert {(c,h):t for (c,h),t in agg.items() if c!=-2}==s8
                    deficit=full-coefficient(agg,-2)
                    assert deficit==prescribed(six,a,b,i,j)
                    if varying:
                        area[i,j]+=deficit*wt
                        peak[i,j]=max(peak[i,j],deficit)
                if not varying:
                    for i,j in allsets:
                        assert deficit==prescribed(six,a,b,i,j)
                        area[i,j]+=deficit*wt
                        peak[i,j]=max(peak[i,j],deficit)
                totals[8]+=5*wt
    assert len(paths)==3150 and set(area.values())=={Q(48,15625)*5**7}and set(peak.values())=={Q(17,252)}
    assert totals=={k:5**k for k in [6,7,8]}
    print('PASS 6,7,8 exact read and skip, all prefixes',dict(totals),'3150 x 16 deficits, mean 48/15625, peak 17/252')
    return doc,allsets,paths
def shape(n,r):
    v=20 if n==188 else 38
    h=Q(22-r,4) if n==188 else Q(76-4*r,15)
    k=0 if n==188 else Q(26+r,15)
    F=228+v-h-4*k
    return v,h,k,F,F+r+24
def reduced(m):
    return tuple(sorted((l,a)for l,a in m.items() if l in (*labs,*split)))
def scan(n,r,doc,allsets,paths):
    v,h,k,F,w=shape(n,r)
    build=module['build']
    p0=e[0]
    roots=build(n,p0,p0,r,0,0,0)['layers'][:2]
    assert roots[0]==doc['layers'][0]
    precheck(roots[1],n)
    pairs=set();count=0
    for m,b,mu in paths:
        nu=advance(roots[1],m,b)
        assert all(mu.get(l,0)==nu.get(l,0)for l in mu.keys()|nu.keys()if l not in (*labs,*split))
        if mu.keys() & q_labs or mu!=nu:
            count+=1
            pairs.add((reduced(mu),reduced(nu)))
        assert all(nu.get(l,0)==(0 if l==172 else mu.get(l,0))+mu.get(172,0)*b0/Q(324)
                   for l,b0 in zip([172,137,13,7],[w,50-v,5*h,5*k],strict=True))
        assert len({mu.get(l,0)/Q(d)-mu.get(l+1,0)/Q(540)for l,d in zip(labs[::2],[212,324,324,324])})==1
    assert count==69
    print('N,r',n,r,'actual weights, affected',count,'distinct pairs restricted to modified labels and recipients',len(pairs))
    common={};diffs={};stored={};nn=0
    for j,q in enumerate(e):
        for i,t,g,z,x,y in product(range(4),(0,1),sorted({0,r*q[0]}),sorted({-6*(q[0]+q[1]),6*(q[0]+q[1])}),(-1,1),(-1,1)):
            data=build(n,e[i],q,r,t,g,z,x,y)
            assert data['layers'][:2]==roots
            rows=data['layers'][2]
            before=allsets[i,j]
            changed={l:decorated(unpack(rows[l]),common,l)for l in (*labs,*split)}
            # All other labels are exactly the base law on these profiles.
            checkkey=i,j
            frozen=[f for l,f in enumerate(rows) if l not in labs]
            if checkkey not in stored:
                stored[checkkey]=frozen
                for l,f in enumerate(rows):
                    if l not in labs:assert decorated(unpack(f))==before[l]
            assert frozen==stored[checkkey]
            for l in split:assert changed[l]==before[l]
            deltas=[]
            # Recompose 172 with actually reached laws and compare each signed component.
            for l in labs:
                if l==172:
                    a=combine(changed,{172:w/324,137:Q(50-v,324),13:Q(5*h,324),7:Q(5*k,324)})
                    raw={key:t0 for key,t0 in a.items() if key[0]!=-2 and t0}
                    assert decorated(raw)=={key:t0 for key,t0 in a.items() if t0}
                else:a=changed[l]
                b0=before[l]
                d0={key:a.get(key,0)-b0.get(key,0)for key in a.keys()|b0.keys()}
                deltas.append({key:t0 for key,t0 in d0.items()if t0})
            for a,b0 in zip(deltas[::2],deltas[1::2],strict=True):
                scale=212 if a is deltas[0]else 324
                assert {k0:-scale*t0/540 for k0,t0 in a.items()}==b0
            assert not any(combine(deltas,{0:212,2:324,4:324,6:324}).values())
            nn+=1
    print('PASS all coupled corners',nn,'single minimizers for all changing 8 x 70 coordinates, raw branch laws and preparation cancel')
    def at(j=0,t=0,g=0,z=0,p=0):
        out=build(n,e[p],e[j],r,t,g,z)['layers'][2]
        return {l:observed(unpack(out[l])) for l in labs}
    orig=at()
    basis=[at(j) for j in range(4)]
    for p in (1,2,3):
        q0=at(p=p)
        assert all(q0[l]==orig[l]for l in labs if l!=168)
    den=dict(zip(labs,[212,540,w,540,324,540,324,540]))
    rates={}
    for l in labs:
        rates[l]=[max(slope(a[l],b[l])for a,b in combinations(basis,2))*den[l]]
    for b,a in [(at(t=1),1),(at(g=r),r or 1),(at(z=6),6)]:
        for l in labs:rates[l].append(slope(orig[l],b[l])*den[l]/a)
    for l in labs[::2]:assert rates[l]==rates[l+1]
    assert rates[172]==[12,F,int(bool(r)),1]
    for l in labs:
        if l==172:continue
        pl=(Q(7,270)if l==168 else 0)+Q(1,500)
        c0,d0,g0,z0=rates[l]
        if r:
            assert d0*w<den[l]*F
            assert pl+(c0+d0*(w/3-24)/F+12*g0+12*z0)/den[l]<Q(1,3)
        assert pl+(c0/4+d0+15*g0+Q(27,2)*z0)/den[l]<Q(4,5)*F/w
    print('displayed TV q,t,g,z for each reflected pair',*[','.join(map(str,rates[l]))for l in labs[::2]])
    if r:
        expected=Q(539,563)if n==188 else Q(139,145)
        for B in [Q(1,3),Q(101,233),Q(7,8),expected]:
            rows=[module['high'](n,1,B,e[0],q)['layers'][2]for q in e]
            seen=[{l:observed(unpack(f))for l,f in enumerate(rr)}for rr in rows]
            assert {l for l in range(n)if any(v[l]!=seen[0][l]for v in seen)}==q_labs
            assert tv(seen[0][172][0],seen[1][172][0])==B
            assert max(slope(a[l],b[l])for a,b in combinations(seen,2)for l in range(n))==B
        print('D=1 input zero e2 -> e1 exact all vertices',expected)
    for d,B in [(2,Q(9,2)),(3,Q(21,2)),(7,Q(58)),(47,Q(2684)if n==188 else Q(5377,2))]:
        r0,lam,(_,R),(_,S)=module['design'](n,d,B)
        if r0!=r:continue
        assert lam*((F+6)*R+(r+6)*S)==w*B
        # Interpolate D+1 rational differences at k/D to evaluate the derivative exactly.
        def scaled(k):
            s=Q(k,d)
            a,b=(module['high'](n,d,B,e[0],q)['layers'][2][172]for q in [(1-s,s,0,0),(1-s,0,0,s)])
            a,b=observed(unpack(a))[0],observed(unpack(b))[0]
            return {j:a.get(j,0)-b.get(j,0)for j in a.keys()|b.keys()}
        # f'(0)=D*sum((-1)^(k-1) choose(D,k) f(k/D)/k), f(0)=0.
        deriv=combine([{}]+[scaled(k)for k in range(1,d+1)],{k:Q(d*(-1)**(k-1)*math.comb(d,k),k)for k in range(1,d+1)})
        assert tv({},deriv)==B
        print('PASS exact rational interpolation of limiting chord D,B',d,B)
def main():
    global machine,module
    print(platform.platform(),platform.machine(),sys.version,'nice',os.nice(0))
    path=U.parent/'exact/data/machine179.json'
    for f in [Path(__file__),path,src/'construct.py',src/'zero188.json.gz',src/'zero189.json.gz',src/'RESULT.ru.md',U/'ref-289/RESULT.ru.md',U/'ref-upper-degree/RESULT.ru.md',U/'stop-seven/joint.tex']:
        print(hashlib.sha256(f.read_bytes()).hexdigest(),f.relative_to(U.parent))
    machine=json.loads(path.read_bytes())
    module=runpy.run_path(str(src/'construct.py'))
    for n in (189,188):
        doc,allsets,paths=base(n)
        for r in (12,0):scan(n,r,doc,allsets,paths)
    print('PASS')
if __name__=='__main__':main()
