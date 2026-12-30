"""A single witness for every real 5 <= d <= 35/3.
Uses the two cap JSON files. No interpolation code or LP solver.
With no arguments, run the exact checks. With rational d, print the pair
[centre,axes] on stdout, leaving check messages on stderr.
"""
import os,sys,runpy,json,contextlib
from pathlib import Path
from fractions import Fraction as Q
from itertools import permutations
from hashlib import sha256
assert __debug__
wd=Path(__file__).resolve().parent
hi=Q(35,3)
checksums={'cap.json':'5eb8784eb549c0eea150fe4bf5a2680b72f61f983c21ba7ca2b9dc9379b5a48d',
           'cap-axes.json':'464dd9011957807949f4e5f15137bdfd884a7935df5159b9278a7421ff3c7137'}
def read(name):
    a=(wd/name).read_bytes()
    assert sha256(a).hexdigest()==checksums[name]
    return json.loads(a)
def add(row,k,amount):
    k=str(k)
    m=Q(row.get(k,'0'))+amount
    assert m>=0
    if m:row[k]=str(m)
    else:row.pop(k,None)
def build(d):
    assert 5<=d<=hi
    t=(hi-d)/(hi-5)
    doc,axes=read('cap.json'),read('cap-axes.json')
    a,mid,last=doc['layers']
    all_i=[44,33,26,20]
    factors={}
    for i,k in enumerate(all_i,1):
        j=165+5*i
        n=j-3
        s=[29,23,21,20][i-1]
        u=[139,137,135,134][i-1]
        old=hi if i==1 else Q(21,2)
        ds=t*[Q(20,3),Q(40,9),Q(0),Q(0)][i-1]
        du=t*[Q(0),Q(19,18),Q(11,2),Q(11,2)][i-1]
        new=old-ds-du
        assert new==(d if i==1 else 5+Q(33,40)*(d-5))
        assert 9*d/10<=new<=d
        m=Q(75,2)-old
        assert last[s]['skip']=={str(s):'1'} and all(not row for row in last[s]['read'])
        assert not last[u]['skip'] and all(len(row)==1 and list(row.values())==['1'] for row in last[u]['read'])
        assert all(l!=s and l!=u for _,l,*_ in axes)
        seenD,seenN=set(),set()
        for state,r in enumerate(mid):
            for c,row in enumerate([r['next_skip'],*r['next_read']],-1):
                if str(n) in row:
                    assert str(j) in row and (state,c)==(k,0)
                    seenN.add((state,c))
                if str(j) not in row:continue
                seenD.add((state,c))
                if (state,c)==(k,0):
                    scale=Q(123,2)
                    assert Q(row[str(n)])*scale==m
                    add(row,n,(ds+du)/scale)
                else:
                    scale=Q(69)
                    add(row,s,ds/scale)
                    add(row,u,du/scale)
                assert Q(row[str(j)])*scale==old
                add(row,j,-(ds+du)/scale)
        assert seenD=={(k,0)}|{(k+1,h) for h in range(1,5)if h!=i}
        assert seenN=={(k,0)}
        for l,before,after,sign in [(j,old,new,-1),(n,m,m+ds+du,1)]:
            row=last[l]
            factors[l]=before/after
            for r in [row['skip'],*row['read']]:
                for y,x in r.items():r[y]=str(before*Q(x)/after)
            add(row['skip'],s,sign*ds/after)
            for r,f in zip(row['read'],last[u]['read'],strict=True):
                add(r,next(iter(f)),sign*du/after)
    for r in axes:
        if r[1] in factors:
            r[4:]=[str(Q(x)*factors[r[1]])for x in r[4:]]
    if d==hi:assert doc==read('cap.json') and axes==read('cap-axes.json')
    return doc,axes
def independent_slopes(axes):
    labels={r[1]for r in axes}
    out={}
    for l in labels:
        for c in range(5):
            law={}
            for _,ll,b,y,*v in axes:
                if l==ll and b in (-1,c):
                    r=law.setdefault(y,[Q()]*8)
                    for k,x in enumerate(v):r[k]+=Q(x)
            for off in (0,4):
                norm=max(sum((abs(r[off+i]-r[off+j]) for r in law.values()),Q())/2
                         for i,j in permutations(range(4),2))
                if norm:out[l,off]=max(out.get((l,off),Q()),norm)
    assert len(labels)==len(out)==22 and sum(not t for _,t in out)==14
    return out
def run():
    check=runpy.run_path(str(wd.parent/'read-joint89'/'verify.py'))['verify']
    for d in ([Q(sys.argv[1])] if len(sys.argv)>1 else [hi,Q(5),Q(50,9),Q(25,3),Q(9),Q(10),Q(11),hi-Q(1,1000)]):
        doc,axes=build(d)
        norms=independent_slopes(axes)
        for i in range(1,5):
            h=d if i==1 else 5+Q(33,40)*(d-5)
            j=165+5*i
            assert norms[j,0]*h==(Q(5,3)if i==1 else Q(3,2))
            assert norms[j-3,4]*(Q(75,2)-h)==Q(3,4)
        assert max(x for (j,t),x in norms.items() if not t and j not in {170,175,180,185})==Q(1,7)
        assert max(x for (j,t),x in norms.items() if t and j not in {167,172,177,182})<=Q(3,130)
        print('PASS independent observed slopes d',d,'Lp',Q(5,3)/d,'Lq',3/(150-4*d))
        check(doc,axes,Q(5,3)/d,3/(150-4*d))
    return doc,axes
if __name__=='__main__':
    if len(sys.argv)==1:run()
    else:
        with contextlib.redirect_stdout(sys.stderr):data=run()
        print(json.dumps(data,sort_keys=True,separators=(',',':')))
