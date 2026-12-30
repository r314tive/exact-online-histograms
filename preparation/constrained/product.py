"""The full set of mean-minimizing profiles for the six-letter distribution.

A product of probability simplices on the four ordinary symbols. All indices
start at zero. No floating-point optimization needed. Two vertices suffice
by the checked permutation action. --emit a b prints a witness at (e_a,e_b).
"""
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter,defaultdict
from hashlib import sha256
from contextlib import redirect_stdout,nullcontext
import json,sys,runpy

if not __debug__:raise SystemExit('Enable assertions')
here=Path(__file__).resolve().parent
env=runpy.run_path(str(here/'face_check.py'))
Basis=env['Basis']
sy=env['sy']
def center(lp):
    ref=env['positive'](lp)
    original=json.loads((here/'horizon.json').read_bytes())
    for i,k in enumerate(lp.var):
        if k[0]=='k':
            v=56*sum((Q(x) for x in original['layers'][1][k[1]]['skip'].values()),Q())
            if v:ref[i]=v
    ref[lp.var.index(('cost',))]=Q(68,3)
    return ref
def price(w,b,a,d):
    if len(set(w))!=4 or w.count(0)<2:return Q()
    i=next(i for i in range(1,5) if i not in w)
    y=4*int(i==a)-1
    x=y+int(i==d)-Q(1,4)
    return Q(w.count(0),3)*(y if b else x)
def demand(lp,costs,v):
    assert min(v.values())>=0
    for r,(lo,hi) in zip(lp.rows,lp.bounds,strict=True):
        assert lo<=sum(w*v.get(k,0) for k,w in r.items())<=hi
    fees={p:best-sum(v.get(i,0)*r for i,r in prep.items())
          for p,(best,prep,n) in costs.items()}
    assert max(fees.values())==Q(68,3)
    assert sum(fees[p]*n for p,(_,_,n) in costs.items())==80640
    return fees
def facets(lp,costs,allow,ref):
    def short(r):return {k:x for k,x in r.items() if k in allow}
    rows=[short(r) for r,(l,u) in zip(lp.rows,lp.bounds,strict=True) if l==u]
    basis=Basis()
    assert basis.fill(rows)==9024
    idx={v:i for i,v in enumerate(lp.var)}
    h=(0,0,0,2,3,4)
    x,y=[Counter({k:-t for k,t in short(costs[h,b][1]).items()}) for b in (0,2)]
    for form,shift,rhs in [
        (y,1,{(20,0,2,26):Q(123,112),(26,0,2,27):Q(123,112)}),
        (Counter({k:x[k]-y[k] for k in set(x)|set(y)}),Q(1,4),{(45,0,2,9):Q(69,56)})
    ]:
        lhs=Counter(form)
        assert all(idx[k] in allow and t>0 for k,t in rhs.items())
        assert sum(ref.get(idx[k],0)*t for k,t in rhs.items())==shift
        for k,t in rhs.items():lhs[idx[k]]-=t
        assert not basis.reduce(lhs)
    print('PASS y_1+1 and x_1-y_1+1/4 are nonnegative linear forms, all letters by relabelling')

def vertex(lp,ref,d):
    raw=json.loads((here/('vsol1-'+('same' if d==1 else 'different')+'.json')).read_bytes(),
                   object_pairs_hook=env['wide']['unique'])
    v=Counter(ref)
    for k,t in raw.items():
        i=int(k)
        assert str(i)==k and 0<=i<len(lp.var) and len(lp.var[i])==4
        v[i]+=Q(t)
    return {i:x for i,x in v.items() if x}
lib=runpy.run_path(str(here/'relax.py'))
src=lib['env']['src']
def permute(lp,v,incoming,a,d):
    vals=lib['Y']
    idx={k:i for i,k in enumerate(lp.var)}
    orig=src['simple']('machine179')
    p,state=next((p,s) for p,s in sy['state_maps'](orig,lib['env']) if p[1]==a and p[incoming]==d)
    letter=lambda i:i if i<0 else p[i]
    word=lambda v:tuple(sorted(p[i] for i in v))
    hist=[vals.index(word(x)) for x in vals]
    def move(k):
        if k[0]=='k':return ('k',state[k[1]])
        if k[0]=='cost':return k
        i,b,c,t=k
        return state[i],letter(b),letter(c),word(t) if c==-2 else hist[t]
    out={idx[move(lp.var[i])]:x for i,x in v.items()}
    assert len(out)==len(v)
    return out

def machine(lp,v):
    doc=src['simple']('machine179')
    resp=defaultdict(Counter)
    pre=Counter()
    for k,t in v.items():
        name=lp.var[k]
        if len(name)!=4:continue
        i,b,c,j=name
        if c==-2:
            pre[i,b]+=t
            for key in lib['pn'][j]:resp[i,b][key]+=t
        else:resp[i,b][c,j]+=t
    last=[]
    idx={}
    for i,r in enumerate(doc['layers'][1]):
        sk=sum(map(Q,r['skip'].values()),Q())
        r.update(next_skip={},next_read=[{} for _ in range(5)])
        for b in range(-1,5):
            prob=sk if b<0 else 1-sk
            if not prob:
                assert not resp[i,b]
                continue
            row={'skip':{},'read':[{} for _ in range(5)]}
            for (c,t),mass in sorted(resp[i,b].items()):
                dst=row['skip'] if c==-1 else row['read'][c]
                dst[str(t)]=str(mass/(56*prob))
            measure,u=lib['env']['components'](row)
            assert all(sum(x for (tag,t),x in measure.items() if tag in (-1,c))==1 for c in range(5))
            assert 56*prob*u==pre[i,b]
            key=tuple(sorted(measure.items()))
            if key not in idx:idx[key]=len(last);last.append(row)
            dest=r['next_skip'] if b==-1 else r['next_read'][b]
            dest[str(idx[key])]=str(prob)
    doc['layers'][2]=last
    return doc
def encoded(doc):
    return (json.dumps(doc,sort_keys=True,separators=(',',':'))+'\n').encode()
def run(emit=None):
    lp,costs,allow=env['exposed']()
    env['linear'](lp,costs,allow)
    ref=center(lp)
    assert ref.keys()<=allow
    assert encoded(machine(lp,ref))==(here/'horizon.json').read_bytes()
    base=demand(lp,costs,ref)
    facets(lp,costs,allow,ref)
    reps={k:vertex(lp,ref,k) for k in (1,2)}
    output=None
    for a in range(1,5):
        for d in range(1,5):
            k=1 if a==d else 2
            vals=permute(lp,reps[k],k,a,d)
            assert vals.keys()<=allow
            assert all(vals.get(i,0)==ref.get(i,0) for i,col in enumerate(lp.var) if col[0]=='k')
            fees=demand(lp,costs,vals)
            assert all(fees[w,b]-v==price(w,b,a,d) for (w,b),v in base.items())
            doc=machine(lp,vals)
            raw=encoded(doc)
            print('PASS vertex',a,d,len(doc['layers'][2]),sha256(raw).hexdigest())
            if emit==(a,d):output=raw
    print('PASS full product of two 3-dimensional simplices with 16 vertices')
    return output
if __name__=='__main__':
    args=sys.argv[1:]
    emit=None
    if args:
        if len(args)!=3 or args[0]!='--emit' or any(a not in ('1','2','3','4') for a in args[1:]):
            raise SystemExit('Use --emit a b with two indices in 1..4, or no arguments')
        emit=tuple(map(int,args[1:]))
    with (redirect_stdout(sys.stderr) if emit else nullcontext()):out=run(emit)
    if emit:sys.stdout.buffer.write(out)
