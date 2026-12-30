"""Reproduce the 191-label separated family from the four q certificates and JSON prefix."""
import sys,runpy
from pathlib import Path
outdir=Path(__file__).resolve().parent
write='--write' in sys.argv
sys.argv=['verify.py','--separated']
globals().update({k:v for k,v in runpy.run_path(str(outdir/'verify.py')).items() if not k.startswith('_')})
Z={1:rows}
qmov=set(N.values())|set(Pstar.values())
for j in I[1:]:
    zz=certload(f'separated-q{j}.json')
    other={ab:v for ab,v in rows.items() if ab not in qmov}
    for ab in qmov:other[ab]=Counter()
    for key,v in zz.items():
        s,t,c,w=names[int(key)]
        assert (s,t) in qmov and Q(v)>0
        other[s,t][c,w]=Q(v)
    for ab in qmov:assert mass(other[ab])==mass(rows[ab]);maximal(other[ab])
    Z[j]=other
for ab in qmov:common([v[ab] for v in Z.values()])
def labels(y,qq):
    qrows=Z[qq]
    ret={**old['fixed']};tx={**solved}
    for i in I:
        k=171+5*(i-1)
        Mvar,Avar=dyn(y,i);Mc,Ac=dyn(center,i)
        Mwhole=scaled(qrows[M[i]],a)
        add(Mwhole,difference(Mvar,Mc),1)
        Qwhole=scaled(qrows[Qb[i]],b)
        add(Qwhole,difference(Avar,Ac),1)
        Nr=difference(scaled(qrows[N[i]],a),Ac)
        Pwhole=scaled(qrows[Pstar[i]],b)
        for t,(r0,s0) in enumerate([(Mwhole,a),(Nr,a),(Pwhole,b),(Qwhole,b),(Avar,b)]):
            maximal(r0)
            ret[k+t]=scaled(r0,1/mass(r0))
        tx[M[i]]=Counter({k:mass(Mwhole)/a})
        tx[N[i]]=Counter({k+1:mass(Nr)/a,k+4:mass(Avar)/a})
        tx[Pstar[i]]=Counter({k+2:mass(Pwhole)/b})
        tx[Qb[i]]=Counter({k+3:mass(Qwhole)/b})
        for j in set(I)-{i}:
            ab=(K[i]+1,j)
            tx[ab]=tx[ab].copy()
            tx[ab][k+4]=mass(Avar)/b
    return ret,tx
def bare(q):
    out=Counter()
    for (c,v),x in q.items():
        if c<0:
            if c==-1:out[-1,Y.index(v)]+=x
            else:
                for k in A:out[k,Y.index(tuple(sorted((*v,k))))]+=x
        else:out[c,Y.index(tuple(sorted((*v,c))))]+=x
    return out
stars={h:next(t for t in trees if all(h in e for e in t)) for h in I}
tables={}
fixed_routes=None
for h,j in product(I,repeat=2):
    ll,rr=labels(trees[stars[h]],j)
    if fixed_routes is None:fixed_routes=rr
    assert rr==fixed_routes
    assert len(ll)==191 and len(rr)==1049
    for ab,receipt in rr.items():
        v0=old['mix'](ll,receipt)
        target=td[stars[h]].get(ab,rows[ab]).copy()
        if ab in qmov:add(target,difference(Z[j][ab],rows[ab]),1)
        assert v0==target
    tables[h,j]=ll
for t in range(191):common([z[t] for z in tables.values()])
pidx={171+5*(i-1)+j for i in I for j in (0,3,4)}
qidx={171+5*(i-1)+j for i in I for j in (1,2)}
assert len(pidx)==12 and len(qidx)==8
for w in I:
    assert {t for t in range(191) if any(tables[w,1][t]!=tables[w,j][t]for j in I)}==qidx
    assert {t for t in range(191) if any(tables[1,w][t]!=tables[j,w][t]for j in I)}==pidx
def raw(row):
    return {'skip':{str(k):str(x) for (a0,k),x in row.items()if a0==-1},
            'read':[{str(k):str(x) for (a0,k),x in row.items()if a0==c} for c in A]}
for s,layer in enumerate(doc['layers'][1]):
    layer['next_skip']={str(k):str(x/56) for k,x in rr.get((s,-1),{}).items()}
    layer['next_read']=[{str(k):str(x/56) for k,x in rr.get((s,c),{}).items()}for c in A]
end=[];axes=[]
for t in range(191):
    vertices={key:bare(ll[t]) for key,ll in tables.items()}
    avg=Counter()
    for c,l in sorted(set().union(*vertices.values())):
        v={key:Q(val[c,l]) for key,val in vertices.items()}
        avg[c,l]=sum(v.values())/16
        p=[sum(v[i,j]for j in I)/4-avg[c,l]for i in I]
        q=[sum(v[i,j]for i in I)/4-avg[c,l]for j in I]
        assert all(v[i,j]==avg[c,l]+p[i-1]+q[j-1]for i,j in v)
        if any(p+q):axes.append([1,t,c,l,*map(str,p+q)])
    end.append(raw(avg))
doc['layers'][2]=end
for file,item in [('separated191.json',doc),('separated191-axes.json',axes)]:
    path=wd/file
    data=(json.dumps(item,separators=(',',':'),sort_keys=True)+'\n').encode()
    if write:
        with path.open('xb') as f:f.write(data)
    assert path.read_bytes()==data
    print(file,hashlib.sha256(data).hexdigest())
print('PASS 191 labels, 1 common T, disjoint 12 p and 8 q labels,',len(axes),'entries')
