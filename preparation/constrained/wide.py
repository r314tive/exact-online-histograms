"""Solver-free proof of the two lower bounds with only mu at time six fixed.
Mode --emit writes the unbounded-terminal witness to stdout as JSON.
The regular check emits labels, sizes and digest. Logs go to stderr on --emit.
"""
from pathlib import Path
from fractions import Fraction as Q
from collections import defaultdict, Counter
from hashlib import sha256
from contextlib import redirect_stdout, nullcontext
import json,sys,runpy

if not __debug__:raise SystemExit('Enable assertions')
here=Path(__file__).resolve().parent
sy=runpy.run_path(str(here/'symmetric.py'))
def unique(pairs):
    assert len(pairs)==len(dict(pairs))
    return dict(pairs)
def sparse(name,n):
    raw=json.loads((here/('wide-'+name+'.json')).read_bytes(),object_pairs_hook=unique)
    values={int(i):Q(v) for i,v in raw.items()}
    assert len(values)==len(raw) and all(0<=i<n and v!=0 for i,v in values.items())
    return values
def lower():
    lib,doc,lp,peak,go,offset,costs=sy['read']('bare')
    assert offset==15524250
    # The quotient function checks closure of the complete row and column
    # systems and invariance of the objective under adjacent transpositions.
    q,j,obj,cv=sy['quotient'](doc,lib['env'],lp,peak,go,validate=True)
    assert (len(lp.var),len(lp.rows),len(q.var),len(q.rows))==(39177,59939,2506,3508)
    for name in ['peak','mean']:
        dual=sparse(name,len(q.rows))
        slack=Counter({j:1} if name=='peak' else obj)
        value=Q(0)
        for t,v in dual.items():
            lo,hi=q.bounds[t]
            edge=lo if v>0 else hi
            assert isinstance(edge,(int,Q))
            value+=v*edge
            for i,c in q.rows[t].items():
                assert isinstance(c,(int,Q))
                slack[i]-=v*c
        assert min(slack.values())>=0
        fee=value/336 if name=='peak' else (value+offset)/(336*5**7)
        assert fee==(Q(17,252) if name=='peak' else Q(48,15625))
        print('PASS lower bound',name,len(dual),'nonzero multipliers',value,'objective',fee)
def upper():
    lib,doc,lp,peak,go,offset,costs=sy['read']('fixed')
    q,j,obj,cv=sy['quotient'](doc,lib['env'],lp,peak,go)
    values=sparse('primal',len(q.var))
    sol=[values.get(u,Q(0)) for u in cv]
    assert len(sol)==len(lp.var)==38856 and min(sol)>=0
    assert all(lo<=sum(sol[k]*v for k,v in row.items())<=hi for row,(lo,hi) in zip(lp.rows,lp.bounds,strict=True))
    assert sol[peak]==Q(68,3) and sum(sol[k]*v for k,v in go.items())==-15443610
    print('PASS upper bound, nonnegative solution of',len(lp.rows),'full constraints')
    # Reconstitute last-state laws after forgetting the split into prepared
    # and flexible reads. The common submeasure is checked independently.
    resp=defaultdict(Counter)
    pre=Counter()
    for col,p in zip(lp.var,sol):
        if not p or col==('cost',):continue
        i,b,c,t=col
        if c==-2:
            pre[i,b]+=p
            for key in lib['pn'][t]:resp[i,b][key]+=p
        else:resp[i,b][c,t]+=p
    output=[]
    names={}
    for i,mid in enumerate(doc['layers'][1]):
        sk=sum(map(Q,mid['skip'].values()))
        mid.update(next_skip={},next_read=[{} for _ in range(5)])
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
            if key not in names:names[key]=len(output);output.append(row)
            dest=mid['next_skip'] if b==-1 else mid['next_read'][b]
            dest[str(names[key])]=str(prob)
    doc['layers'][2]=output
    print('PASS normalized and deduplicated',len(output),'terminal states')
    return doc
def encoded():
    return (json.dumps(upper(),sort_keys=True,separators=(',',':'))+'\n').encode('ascii')
if __name__=='__main__':
    args=sys.argv[1:]
    if args not in ([],['--emit']):raise SystemExit('Use --emit or no arguments')
    with (redirect_stdout(sys.stderr) if args else nullcontext()):
        lower()
        blob=encoded()
        print('PASS construct',len(blob),'bytes',sha256(blob).hexdigest())
    if args:sys.stdout.buffer.write(blob)
