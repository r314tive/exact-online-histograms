"""One width-188 family on 5 <= d <= (161+sqrt(65521))/44.
With no arguments, run checks. With one d (rational, a~b, or H), emit
[centre, axes] using a~b to mean a+b*sqrt(65521)."""
from pathlib import Path
from contextlib import redirect_stdout, nullcontext
from itertools import combinations_with_replacement,combinations
import runpy, os, sys, json
from fractions import Fraction as F
assert __debug__
wd=Path(__file__).resolve().parent
env=runpy.run_path(str(wd/'check.py'))
H,num,get,verifier=map(env.get,('H','number','get','verifier'))
I={1,2,3,4}
Y=list(combinations_with_replacement(range(5),5))
def y(*v):return str(Y.index(tuple(sorted(v))))
def add(row,key,x):
    v=num(row.get(key,0))+x
    assert v>=0,(key,v)
    if v:row[key]=str(v)
    else:row.pop(key,None)
def build(d):
    assert 5<=d<=H
    doc,axes=get()
    _,mid,last=doc['layers']
    m=F(75,2)-H
    f=H-d
    t=f/(H-5)
    factors={}
    def change(l,before,after,skip,ds,U=None,du=0):
        assert before+ds+du==after>0
        row=last[l]
        for part in [row['skip'],*row['read']]:
            for key,old in part.items():part[key]=str(num(old)*before/after)
        add(row['skip'],skip,ds/after)
        if du:
            for c,part in enumerate(row['read']):add(part,y(*U,c),du/after)
        factors[l]=before/after
    def column(l):
        return {(s,c):row for s,line in enumerate(mid)
                for c,row in enumerate([line['next_skip'],*line['next_read']],-1)
                if str(l)in row}
    for i,k in enumerate((44,33,26,20),1):
        a=165+5*i;n=a-3
        U=(0,*sorted(I-{i}))
        s=y(0,*U)
        u=(139,137,135,134)[i-1]
        assert last[int(s)]=={'read':[{}for _ in range(5)],'skip':{s:'1'}}
        assert last[u]=={'read':[{y(*U,c):'1'}for c in range(5)],'skip':{}}
        assert not any(l in (u,int(s)) for _,l,*_ in axes)
        assert set(column(n))=={(k,0)}
        places=column(a)
        assert set(places)=={(k,0)}|{(k+1,h) for h in I-{i}}
        sw=H*num(last[a]['skip'][s])
        assert not any(l==a and c==-1 for _,l,c,*_ in axes)
        if i==1:
            assert sw==H-3
            ds=f;du=0
        else:
            assert 0<=sw<=H-5
            ds=t*sw;du=f-ds
            for c in range(5):
                key=y(*U,c)
                floor=H-5-sw
                assert H*num(last[a]['read'][c].get(key,0))>=floor
                assert not any(l==a and b==c and str(j)==key for _,l,b,j,*_ in axes)
        for (z,c),row in places.items():
            scale=F(123,2)if c==0 else 69
            assert scale*num(row[str(a)])==H
            add(row,str(a),-f/scale)
            if c==0:
                assert num(row[str(n)])*scale==m
                add(row,str(n),f/scale)
            else:
                add(row,s,ds/scale)
                add(row,str(u),du/scale)
        change(a,H,d,s,-ds,U,-du)
        change(n,m,m+f,s,ds,U,du)
    # P*_1 is filled only from its own q-varying label and rho.
    a=186;n=168;s='29'
    b=H+F(15,2)
    assert b*num(last[a]['skip'][s])>=H-5
    assert not any(l==a and c==-1 for _,l,c,*_ in axes)
    assert set(column(n))=={(45,0)}
    assert set(column(a))>set(column(n))
    for pos,row in column(a).items():
        old=num(row[str(a)])
        delta=old*f/b
        add(row,str(a),-delta)
        if pos==(45,0):
            assert 69*old==b and 69*num(row[str(n)])==m
            add(row,str(n),delta)
        else:add(row,s,delta)
    change(a,b,b-f,s,-f)
    change(n,m,m+f,s,f)
    for z in axes:
        if z[1] in factors:z[4:]=[str(num(x)*factors[z[1]])for x in z[4:]]
    if d==H:assert [doc,axes]==get()
    return doc,axes
def targets(d):return 2/d,3/(150-4*d)
def slopes(raw,d):
    p,q=targets(d)
    m={}
    for _,l,c,h,*v in raw:
        for i in (range(5) if c==-1 else [c]):
            z=m.setdefault((l,i),{}).setdefault(h,[F()]*8)
            for k,x in enumerate(v):z[k]+=num(x)
    costs={}
    for (l,c),law in m.items():
        for h in (0,4):
            for i,j in combinations(range(h,h+4),2):
                v=sum(abs(s[i]-s[j])for s in law.values())*F(1,2)
                if v:costs[l,h]=max(costs.get((l,h),0),v)
    assert len(costs)==len({l for l,h in costs})==22
    assert all(costs[l,0]==p for l in (170,175,180,185))
    assert all(costs[l,4]==q for l in (167,168,172,177,182))
    assert costs[186,0]==(2/H)*(H+F(15,2))/(d+F(15,2))<=p
    assert costs[187,0]==2/H<=p
    assert all(v<=F(3,130) for (l,h),v in costs.items() if h==4 and l not in (167,168,172,177,182))
    print('PASS ordinary and special TV checks',d,p,q,flush=True)
if __name__=='__main__':
    out=len(sys.argv)>1
    with redirect_stdout(sys.stderr)if out else nullcontext():
        check=verifier()
        for d in ([H if sys.argv[1]=='H'else num(sys.argv[1])]if out else [H,F(5),F(8),F(28,3),F(379,40),H-F(1,10**9)]):
            doc,axes=build(d)
            slopes(axes,d)
            check(doc,axes,*targets(d))
            print('PASS family d',d,flush=True)
    if out:print(json.dumps([doc,axes],sort_keys=True,separators=(',',':')))
