"""Replay the action-erasure census on the Q2 stream. The orbit audit
uses all 120 permutations, not the decoder's sorting method. Its input
is the very same read records that are later rebound to the graph.
The original reference counts were measured directly on D15F1 and
independently checked from the uncompressed JSON representation.
"""
from pathlib import Path
import math,resource,sys,lzma,json,hashlib,time
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations, product, combinations_with_replacement
HERE=Path(__file__).resolve().parent
KIT=HERE.parent
sys.path.insert(0,str(KIT/'convert'))
import verify_fold as f
sys.path.insert(0,str(HERE))
import unmix as u
A=tuple(range(5))
OLD=[bytes(s.count(i) for i in A) for s in combinations_with_replacement(A,4)]
ID={z:i for i,z in enumerate(OLD)}
Y={tuple([a,y]):y[:a]+bytes([y[a]-1])+y[a+1:] for a in A for y in f.ANSWERS if y[a]}
@lru_cache(maxsize=64)
def orbit_tables(partition):
    perms=[p for p in permutations(A) if all(partition[i]==partition[p[i]] for i in A)]
    assert len(perms)==math.prod(math.factorial(k) for k in Counter(partition).values())
    def move(z,p):return bytes(z[p[i]] for i in A)
    old={};to_col={};size={};minimum={};extent=Counter()
    for z in OLD:
        images={move(z,p) for p in perms}
        j=ID[min(images)]
        to_col[z]=j
        if j in old:continue
        old[j]=images
        size[j]=len(images)
        vals=[len({move(z,p) for p in perms if p[a]==a}) for a in A]
        minimum[j]=min(vals)
        assert any(z[i]!=z[0] for i in A)
    pairs={}
    tally=0
    for a,z in product(A,OLD):
        if (a,z) in pairs:continue
        j=to_col[z]
        images={(p.index(a),move(z,p)) for p in perms}
        k=len(images)
        # One variable per diagonal orbit. The detector must see exactly one
        # representative of this orbit whenever a tied seed is positive.
        sig=1<<tally
        tally+=1
        counts=Counter(b for b,_ in images)
        factor=tuple(counts[i] for i in A)
        extent[j]|=sig
        for b,t in images:
            assert (b,t) not in pairs and to_col[t]==j
            pairs[b,t]=j,sig,k,factor,int(max(t)>1)
    assert len(pairs)==350
    assert sum(size.values())==70
    return pairs,size,minimum,extent,len(set(partition))
@lru_cache(maxsize=8192)
def part(c,g,h):
    labels={}
    return tuple(labels.setdefault((c[i],g[i],i if i in h else -1),len(labels)) for i in A)
@lru_cache(maxsize=8192)
def context(c,buf):
    g=buf[:5];h=buf[5:]
    return orbit_tables(part(c,g,h))
def data(name,ref):
    case=name.split('-')[1]
    refq=json.loads((HERE/'verified.json').read_text(encoding="ascii"))[case]
    path=HERE/'data'/(case+'.d15v3')
    assert all(refq[tag]==ref[tag] for tag in ('raw','records','derived'))
    with path.open('rb') as src:
        assert [path.stat().st_size,hashlib.file_digest(src,'sha256').hexdigest()]==refq['packed']
        src.seek(0)
        assert src.readline()==u.transport.V3 and src.readline()==case.encode()+b'\n'
        R=int(src.readline());assert R==ref['scale']
        yield from u.frames(src,R,bytes(map(int,case)),False,outer=True)

def validate(c,g,h,a,case):
    split=case in ('22100','21110','11111')
    b=7 if case=='50000' else 6 if case=='41000' else 5
    assert int(split)<=len(h)<10-b and sum(g)<=b and (sum(g)<b or 5 in h)
    assert a in A and all(d<=5 for d in h)
    # Minimum block histogram and minimum relabeling of a transcript
    # inside equal (c_i,g_i) classes. The skip sentinel is fixed.
    for i,j in pairs_ij:
        if c[i]!=c[j]:continue
        assert g[i]<=g[j],(case,g,'histogram')
        if g[i]!=g[j]:continue
        order=h+bytes([a])
        if j in order:
            assert i in order and order.index(i)<order.index(j),(case,g,order,'transcript')
    available=bytes(c[i]+g[i]+h.count(i) for i in A)
    labels=part(c,g,h+bytes([a]))
    # A finite set of admissible old responses, independent of weights.
    return admissible(available,labels)

pairs_ij=tuple((i,j) for i in A for j in A if i<j)
@lru_cache(maxsize=1024)
def admissible(available,labels):
    return frozenset(z for z in OLD
        if all(z[i]<=available[i] for i in A) and
           all(z[i]<=z[j] for i,j in pairs_ij if labels[i]==labels[j]))

class Table:
    __slots__='wide','seen','flat','same','nsmall','smallmask','small'
    def __init__(self):
        self.wide={}
        self.seen=0
        self.flat=[0]*5
        self.same={}
        self.nsmall=0
        self.smallmask=0
        self.small=True
def run(case):
    c=bytes(map(int,case))
    name,ref=next((k,r) for k,r in json.loads((KIT/'convert/reference.json').read_text()).items() if k.split('-')[1]==case)
    states={}
    n=0
    stats=Counter()
    prev=None
    for key,v in data(name,ref):
        n+=1
        if key[3]!=88 or key[-15:-13]==b'-1':continue
        raw=key[7:-13]
        if raw!=prev:
            prev=raw
            g=key[7:16:2].translate(f.DIGITS)
            hh=key[19:-13].replace(b'-1',b'5')[::2].translate(f.DIGITS)
            a=hh[-1];stamp=g+hh[:-1]
            allowed=validate(c,g,hh[:-1],a,case)
            pairs=context(c,stamp)[0]
            if stamp not in states:states[stamp]=Table()
            d=states[stamp]
        y=key[-10:-1:2].translate(f.DIGITS)
        z=Y[a,y]
        assert z in allowed,(case,stamp,a,z,"old response unavailable or noncanonical")
        j,sig,k,factor,wide=pairs[a,z]
        assert v>0
        if wide:
            stats['repeated_entries']+=1
            assert not d.seen&sig
            d.seen|=sig
            assert d.wide.setdefault(j,v)==v,(stamp,a,y,v,'tied weight')
        else:
            stats['simple_entries']+=1
            assert not d.smallmask&sig
            d.smallmask|=sig
            for b,m in enumerate(factor):d.flat[b]+=m*v
            d.nsmall+=k
            if d.same.setdefault(j,v)!=v:d.small=False
    assert n==ref['records']
    counts=Counter()
    for stamp,d in states.items():
        stats['active_read_contexts']+=1
        pairs,size,minimum,extent,r=context(c,stamp)
        assert len(set(d.flat))==1,(stamp,d.flat)
        if d.same:
            stats['small_active']+=1
            if d.small and sum(extent[j] for j in d.same)==d.smallmask:
                stats['small_tied']+=1
            stats['simple_variables']+=len(d.same)
            stats['simple_expanded']+=d.nsmall
        if not d.wide:continue
        stats['repeated_active']+=1
        assert d.seen==sum(extent[j] for j in d.wide),(stamp,'missing action or orbit')
        m=sum(size[j] for j in d.wide)
        s=min(minimum[j] for j in d.wide)
        h=d.seen.bit_count()
        t=len(d.wide)
        stats['repeated_seeds']+=t
        stats['repeated_expanded']+=5*m
        stats['repeated_orbits']+=h
        extra=h-r-t+1
        assert (extra==0)==(m==1),(stamp,extra,m)
        stats['additional_constraints']+=extra
        if m==1:stats['forced_by_symmetry_and_row_sums']+=1
        else:
            assert s>=1 and 2*s<=m
            stats['not_forced']+=1;stats['not_forced_k'+str(s)]+=1
        counts[(r,t,h,m,s)]+=1
    assert stats['repeated_entries']==stats['repeated_orbits']
    assert stats['repeated_seeds']>0
    return dict(stats),[[*k,count] for k,count in sorted(counts.items())]
def main(cases):
    assert __debug__
    for case in cases:
        t=time.monotonic()
        stats,dist=run(case)
        print(case,stats,'signatures',len(dist),'seconds',round(time.monotonic()-t,2),'maxrss',resource.getrusage(0).ru_maxrss,flush=True)
        result=dict(case=case,stats=stats,signatures=dist)
        path=HERE/'counts'/(case+'.json')
        assert json.loads(path.read_text())==result
if __name__=='__main__':main(sys.argv[1:] or '50000 11111 41000 32000 21110 31100 22100'.split())

