"""One exact optimum with two separately minimal projections. No numerical solver."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import json
import runpy
import sys
if not __debug__:
    raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
H=here.parents[1]
v=runpy.run_path(str(here.parent/'pure-review'/'witness.py'))
r=runpy.run_path(str(here.parent/'critique30'/'replay.py'))
A,Y=v['A'],v['Y']
def check():
    bare=runpy.run_path(str(H/'constrained'/'relax_bare.py'))
    doc=bare['env']['src']['simple']('machine179')
    lp,peak,obj,offset,cost=bare['formulate'](doc)
    raw=(here/'search148f190.json').read_bytes()
    print('search148f190.json',sha256(raw).hexdigest())
    src=json.loads(raw,object_pairs_hook=v['unique'])
    vals={int(k):Q(x) for k,x in src.items()}
    assert len(vals)==len(src) and min(vals.values())>0 and 0<=min(vals)<=max(vals)<len(lp.var)
    def dot(form):return sum(x*vals.get(k,0)for k,x in form.items())
    assert len(lp.rows)==59939
    assert all(lo<=dot(row)<=hi for row,(lo,hi) in zip(lp.rows,lp.bounds,strict=True))
    assert Q(offset+dot(obj),336*5**7)==Q(48,15625)
    fees={(h,b):x-dot(t)for (h,b),(x,t,unused)in cost.items()}
    p=[];q=[]
    for i in A[1:]:
        z=(0,0,0,*[a for a in A[1:]if a!=i])
        h=next(h for h,b in fees if tuple(sorted(h))==z and b==i)
        x=(fees[h,i]-Q(7,2))/4
        p.append(x);q.append(fees[h,0]-8-4*x)
    assert sum(p)==sum(q)==1 and min(p+q)>=0
    print('PASS 59,939 LP constraints, mean 48/15625, p and q', *map(str,p), '/',*map(str,q))
    rows={}
    for k,key in enumerate(lp.var):
        if key[0]=='k':
            src=doc['layers'][1][key[1]]
            assert vals.get(k,0)==56*sum(map(Q,src['skip'].values()))
        elif k in vals and len(key)==4:
            i,b,c,t=key
            if c==-2:w=t
            elif c==-1:w=Y[t]
            else:
                x=list(Y[t]);x.remove(c);w=tuple(x)
            row=rows.setdefault((i,b),{})
            assert (c,w)not in row
            row[c,w]=vals[k]
    pure={ab for ab,row in rows.items() if r['pure'](row)}
    assert len(rows)==1049 and len(pure)==926
    L=v['labels']()
    def exact_sum(row,labels,trans):
        z=Counter()
        assert trans and min(trans.values())>0
        for j,t in trans.items():
            for w,x in labels[j].items():z[w]+=t*x
        assert dict(z)==row
    for ab in pure:
        exact_sum(rows[ab],L,v['factor'](L,rows[ab]))
    rank=lambda a:len(v['rank'](a).by)
    assert rank([rows[ab]for ab in sorted(pure)])==len(L)==148
    print('PASS all 926 pure rows, fixed middle laws, exact pure rank and factor size 148')
    # A different basis for representing all the rows at once.
    allL=r['all_labels'](rows)
    routes={ab:r['factor'](ab,z,allL)for ab,z in rows.items()}
    for ab,t in routes.items():exact_sum(rows[ab],allL,t)
    assert len(allL)==190 and set(allL)==set().union(*(set(x)for x in routes.values()))
    assert len(set().union(*(set(routes[ab])for ab in pure)))==160
    proj=lambda row:{w:x for w,x in row.items()if w[0]>=0 or w==(-1,A)}
    Lf={j:proj(z)for j,z in allL.items()if proj(z)}
    assert len(Lf)==30
    for ab in rows.keys()-pure:
        exact_sum(proj(rows[ab]),Lf,{j:x for j,x in routes[ab].items()if j in Lf})
    assert rank([proj(z)for z in rows.values()])==23
    assert rank(list(rows.values()))==180
    print('PASS 30 projected labels for F and S01234, projection rank 23, full branch rank 180')
    labels=list(allL)
    idx={n:i for i,n in enumerate(labels)}
    doc['layers'][2]=[r['terminal'](row)for row in allL.values()]
    def norm(ab):
        return {str(idx[j]):str(x*r['size'](allL[j])/56)for j,x in routes.get(ab,{}).items()}
    for i,z in enumerate(doc['layers'][1]):
        z['next_skip']=norm((i,-1))
        z['next_read']=[norm((i,c))for c in A]
    return doc,p,q
if __name__=='__main__':
    doc,p,q=check()
    section=runpy.run_path(str(H/'constrained'/'section.py'))
    buf=section['normalize'](doc)
    section['verify'](buf,p,q,190)
    out=here/'joint190.json'
    if sys.argv[1:]==['--write']:
        with out.open('xb')as file:file.write(buf)
    else:assert not sys.argv[1:]
    assert out.read_bytes()==buf
    print('PASS width 190, byte match',sha256(buf).hexdigest())
