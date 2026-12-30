"""Recompute all 31 row coarsenings as tables of exact vectors at the 16 corners."""
from fractions import Fraction as Q
import itertools as it,json,os,math,sys,platform
from pathlib import Path
assert __debug__
base=Path(__file__).resolve().parents[1]
print(platform.platform(),sys.version,(os.nice(0) if hasattr(os,'nice') else 'n/a'),flush=True)
def load(path):return json.loads((base/(path+'.json')).read_bytes())
def rows(doc):
    return {(s,b):{int(l):Q(t) for l,t in row.items()} for s,g in enumerate(doc['layers'][1]) for b,row in enumerate([g['next_skip'],*g['next_read']],-1)}
reference=rows(load('refute180/step186/static187'))
K=(44,33,26,20)
N={(k,0):167+5*i for i,k in enumerate(K)}
J=range(16)
A=range(5)
Y=list(it.combinations_with_replacement(A,5))
V=list(it.combinations_with_replacement(A,4))
at={v:[(c,Y.index(tuple(sorted((*v,c))))) for c in A] for v in V}
nil=(0,)*16
def classify(law):
    change=set()
    obs={}
    for (c,y),vec in law.items():
        for j in (A if c<0 else [c]):
            old=obs.get((j,y),nil)
            obs[j,y]=tuple(x+y for x,y in zip(old,vec))
    for g in obs.values():
        for i in J:
            if g[i]!=g[i%4]:change.add('p')
            if g[i]!=g[i-i%4]:change.add('q')
    return change
def minimize(r,v):
    choices=[r.get(k,nil) for k in at[v]]
    m=tuple(map(min,zip(*choices)))
    return m,{j for j in A if choices[j]==m}
def mincost(s,b):
    return max(14,18-s,17-b,18-2*b,19-s-b)
choices=[]
rows_verified=0
for name in ['fixed19','one18','three16','five15','seven14']:
    doc=load('slicelower/'+name)
    tr=rows(doc)
    L=doc['layers'][2]
    mods={z for z in tr if reference[z]!=tr[z]}
    special=sorted(set(N)&mods)
    axis={(l,c,y):tuple(map(Q,r)) for kind,l,c,y,*r in load('slicelower/'+name+'-axes') if kind==1}
    laws=[{(c,int(y)):Q(t) for c,row in enumerate([g['skip'],*g['read']],-1) for y,t in row.items()} for g in L]
    den=math.lcm(*(t.denominator for law in laws for t in law.values()),*(x.denominator for r in axis.values() for x in r))
    law=[{k:(int(t*den),)*16 for k,t in r.items()} for r in laws]
    for (l,c,y),r in axis.items():
        assert sum(r[4:])==sum(r[:4])==0
        old=law[l][c,y]
        vec=tuple(old[i]+int(den*(r[i//4]+r[i%4+4])) for i in J)
        assert min(vec)>=0
        law[l][c,y]=vec
    for g in law:
        assert all(tuple(map(sum,zip(*(t for (b,y),t in g.items() if b in (-1,c)))))==(den,)*16 for c in A)
    moving=list(map(classify,law))
    restored={}
    for z in special:
        target=N[z]
        assert list(reference[z])==[target] and target in tr[z]
        assert {k for k in tr if target in tr[k]}=={z}
        assert sum(tr[z].values())==reference[z][target]
        d=math.lcm(*(t.denominator for t in tr[z].values()))
        weights={l:int(t*d) for l,t in tr[z].items()}
        merged={}
        for l,w in weights.items():
            for k,vec in law[l].items():
                old=merged.get(k,nil)
                merged[k]=tuple(x+w*y for x,y in zip(old,vec))
        for v in V:
            before=[(weights[l],*minimize(law[l],v)) for l in weights]
            after,mins=minimize(merged,v)
            assert mins==set.intersection(*(m for w,vec,m in before)) and mins
            assert after==tuple(sum(w*vec[i] for w,vec,m in before) for i in J)
            rows_verified+=1
        assert 'q' in moving[target]
        restored[target]=classify(merged)
    for mask in it.product((False,True),repeat=len(special)):
        back={z for z,revert in zip(special,mask) if revert}
        new={**tr,**{z:reference[z] for z in back}}
        seen=set().union(*(row.keys() for row in new.values()))
        assert seen==set(range(187))
        final=moving.copy()
        for z in back:final[N[z]]=restored[N[z]]
        s=len(special)-len(back);b=len(mods)-len(special)
        prices=tuple(sum(axis in u for u in final) for axis in ['p','q'])+(sum(map(bool,final)),)
        assert prices==(mincost(s,b),8,21),(name,mask,s,b,prices)
        choices.append((s,b,prices[0]))
    print('PASS',name,'coarsenings',2**len(special),'private',sorted(restored),flush=True)
assert rows_verified==700 and len(choices)==31
for s,b in it.product(range(5),range(4)):
    assert min(p for i,j,p in choices if i<=s and j<=b)==mincost(s,b)
print('PASS 700 pairwise intersections over all donors and 16 corners, 31 masks, 20 capped pairs',sorted(set(choices)))
