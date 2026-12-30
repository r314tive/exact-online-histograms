"""Exact polynomial construction with a movable preparation on 0013.

--emit N D B P Q accepts rational B and rational p,q. With --hidden the
machine agrees with a price-14-everywhere machine at the --known points,
and uses a nonzero polynomial from their vanishing space. Use --four to encode up to four basis equations at once. The result
is affine in p. Width 189 can use 188 labels in the low range.
"""
from pathlib import Path
from fractions import Fraction as Q
import os,sys,runpy,argparse
from collections import Counter
from itertools import product, permutations
from contextlib import redirect_stdout
if not __debug__:raise SystemExit('use python3 -IBS')
folder=Path(__file__).resolve().parent
sample=runpy.run_path(str(folder/'queries.py'))
src=sample['src']
ch=runpy.run_path(str(folder/'chebyshev.py'))
sec,rad,base,c,B0,unit,checkpt,law,radius,E,Y,position=(
    src[key] for key in ('sec','rad','base','c','B0','unit','checkpt','law','radius','E','Y','position'))
I=tuple(range(1,5))
A=range(5)
scale=(None,212,324,324,324)
totals=(None,182,257,288,281)
def H(i,j):return position(0,0,0,*(k for k in I if k not in (i,j)))
def T(j,a):return position(0,0,0,j,a)
def old(i,j,q):return 27+3*q[i-1]+9*q[j-1]
def params(n):
    if n not in (188,189):raise ValueError('require width 188 or 189')
    h=Q(29,4)if n==188 else Q()
    a=241-h
    return h,a,a+24
def parameters(n,d,B):
    h,a,w=params(n)
    if d<1 or B<B0:raise ValueError('require degree >= 1 and B >= 9/212')
    return (0,Q(),(2,3))if B<=Q(1,7)else(n,(w*B-12)/a,(2,3))
def data(q,t,n):
    h,free,w=params(n)
    u={};s={}
    u[2,1],u[2,3],u[2,4]=60*t,(54-h)*(1-t)+h*t,h+(60-h)*t
    s[2,1],s[2,3],s[2,4]=108+(3*h-108)*t,108-(79+4*h)*t,108*t
    for i,b in ((1,-20),(3,10),(4,10)):
        u[i,2]=28+8*q[1]+b*t*(1-4*h/29)
        s[i,2]=108-s[2,i]
        for j in (1,3,4):
            if j!=i:u[i,j]=42+12*q[j-1]-u[2,j]/2
    s[1,3]=Q()
    s[1,4]=totals[1]-s[1,2]-sum(u[1,j]for j in I if j!=1)
    s[3,4]=totals[3]-s[3,2]-sum(u[3,j]for j in I if j!=3)-108
    for (i,j),v in tuple(s.items()):s.setdefault((j,i),108-v)
    delta=13*(1-t)
    for i in I:
        shift=delta if i==2 else -delta if i==4 else Q()
        assert sum(u[i,j]+s[i,j]for j in I if i!=j)==totals[i]+shift
        assert sum(u[j,i]for j in I if i!=j)==84+24*q[i-1]
        for j in I:
            if j==i:continue
            assert 0<=u[i,j]<=60+12*q[j-1]
            assert 0<=s[i,j]<=108 and s[i,j]+s[j,i]==108
    assert 8<=s[3,4]<=72
    return u,s,delta
def add(row,key,x):
    val=Q(row.get(key,0))+x
    assert 0<=val<=1,(key,x,val)
    if val:row[key]=str(val)
    else:row.pop(key,None)
def split(doc,n):
    _,rows,final=doc['layers']
    h,free,w=params(n)
    b=rows[33]['next_read'][0]
    assert Q(b['172'])==Q(18,41)
    def route(l,part):
        assert str(l)not in b or l==172
        b[str(l)]=str(Q(18,41)*part/324)
    route(172,w)
    route(137,30)
    def row(y):return position(*map(int,y))
    def read(y,j):return position(*map(int,y),j)
    assert final[137]=={'skip':{},'read':[{read('0134',j):'1'}for j in A]}
    if n==188:
        route(13,5*h)
        assert final[13]=={'skip':{row('00034'):'3/5'},
               'read':[{read('0003',j):'1/5',read('0004',j):'1/5'}for j in A]}
    else:
        route(188,29)
        final.append({'skip':{row('00014'):'1'},'read':[{}for j in A]})
    def peel(dic,loss):
        cells={y:324*Q(x)for y,x in dic.items()}
        for y,x in loss.items():cells[y]=cells.get(y,0)-x
        assert min(cells.values())>=0
        dic.clear()
        dic.update({y:str(x/w)for y,x in cells.items()if x})
    r=final[172]
    peel(r['skip'],{row('00034'):3*h,row('00014'):29-4*h})
    for j in A:peel(r['read'][j],{read('0134',j):30,read('0003',j):h,read('0004',j):h})
def evaluate_hidden(d,p,q,basis):
    assert len(basis)<=4
    v=sample['evaluate'](d,q)if basis else ()
    f=[sample['dot'](v,row)for row in basis]+[Q()]*(4-len(basis))
    assert all(abs(w)<=1 for w in f)
    return p[1]*f[0]+p[3]*f[1],p[1]*f[2]+p[3]*f[3],any(f)
def build(N,d,B,p,q,basis=(),override=None,xy=None):
    assert checkpt(p)and checkpt(q)
    kind,R,(a,b)=parameters(N,d,B)
    obj=base(p,q)
    final=obj['layers'][2]
    x,y,moves=evaluate_hidden(d,p,q,basis)
    if xy is not None:x,y=map(Q,xy)
    assert max(abs(x),abs(y))<=1
    if not kind:
        g=(212*B-9)*(q[2]-q[3])/2
        u={(i,j):old(i,j,q)for i,j in permutations(I,2)}
        s={(i,j):scale[i]*Q(final[E[i-1]]['skip'].get(H(i,j),0))for i,j in permutations(I,2)}
        delta=Q()
        for i,e in ((1,1),(2,-1)):
            u[i,3]+=e*g
            u[i,4]-=e*g
        assert s[3,4]==0
    else:
        t=ch['scale'](d,R,q,a,b)if override is None else Q(override)
        assert 0<=t<=1
        u,s,delta=data(q,t,kind)
    for i,j,e in ((3,4,1),(4,3,-1)):
        u[i,1]+=e*(-1+x/20)
        u[i,2]+=e*y/20
        s[i,j]+=e*(1-(x+y)/20)
    for i,j in permutations(I,2):
        l=E[i-1]
        key=H(i,j)
        amount=u[i,j]-old(i,j,q)
        skip=s[i,j]-scale[i]*Q(final[l]['skip'].get(key,0))
        assert 0<=u[i,j]<=60+12*q[j-1]
        for ll,f in ((l,Q(1,scale[i])),(l+1,Q(-1,540))):
            row=final[ll]
            add(row['skip'],key,skip*f)
            for letter in A:add(row['read'][letter],T(j,letter),amount*f)
    for i,sign in ((2,-1),(4,1)):
        l=E[i-1]
        for letter in A:
            key=position(0,0,1,3,letter)
            add(final[l]['read'][letter],key,sign*delta/scale[i])
            add(final[l+1]['read'][letter],key,-sign*delta/540)
    if kind:split(obj,kind)
    assert len(final)==(189 if kind==189 else 188)
    return obj,18 if moves else 14
def verify_one(obj,p,q,decode):
    assert c['early'](obj)
    n=len(obj['layers'][2])
    if decode:assert rad['verify'](sec['normalize'](obj),p,q,n,0)
    return obj['layers'][2]
def metrics(N,B,full):
    kind=parameters(N,1,B)[0]
    assert kind in (188,189)
    total=0
    cols=None
    points={}
    for i,j,t in product(range(4),range(4),range(2)):
        p,q=unit(i),unit(j)
        obj,_=build(N,1,B,p,q,override=t)
        if cols is None:cols=obj['layers'][:2]
        assert cols==obj['layers'][:2]
        points[i,j,t]=verify_one(obj,p,q,full)
        total+=1
    slopes=[Counter(),Counter(),Counter()]
    def accumulate(k,x,y):
        slopes[k]|=Counter(c['s']['distance'](points[x],points[y]))
    for i,j in permutations(range(4),2):
        for other,t in product(range(4),range(2)):
            accumulate(0,(i,other,t),(j,other,t))
            accumulate(1,(other,i,t),(other,j,t))
    for i,j in product(range(4),repeat=2):accumulate(2,(i,j,1),(i,j,0))
    p,q,t=slopes
    assert len(p)==14 and max(p.values())==p[170]==Q(1,7)
    assert p[168]==Q(7,270)and set(q)|set(t)=={l+j for l in E for j in (0,1)}
    assert len(set(q)|set(t)|set(p))==21
    h,free,w=params(N)
    weights=[212,w,324,324]
    assert [w*q[l]for w,l in zip(weights,E,strict=True)]==[12,12,12,24]
    expected=[106,free,108,151]if N==188 else [135,free,89,151]
    for i,den in enumerate(weights):
        for off,div in enumerate((den,540)):
            if (i,off)==(1,0):continue
            base=Q(7,270)if (i,off)==(0,1)else Q()
            assert expected[i]*w<div*free
            assert base+Q([12,12,12,24][i],div)+expected[i]*(w/7-12)/(free*div)+Q(1,500)<Q(1,7)
    actual=[w*t[l]for w,l in zip(weights,E,strict=True)]
    assert actual==expected,(N,actual)
    assert [540*q[l+1]for l in E]==[12,12,12,24]
    assert [540*t[l+1]for l in E]==expected
    print('PASS degree assignment',N,'scaled q',*[w*q[l]for w,l in zip(weights,E,strict=True)],'t',*actual)
    # Independent x,y corners certify the hidden perturbations on both pairs.
    cnt=0
    for i,j,t,x,y in product(range(4),range(4),range(2),(-1,1),(-1,1)):
        p,q=unit(i),unit(j)
        obj,_=build(N,1,B,p,q,override=t,xy=(x,y))
        assert cols==obj['layers'][:2]
        v=verify_one(obj,p,q,full and i==0)
        changed=c['s']['distance'](v,points[i,j,t])
        assert set(changed)=={177,178,182,183}
        assert max(changed.values())<=Q(1,3240)
        cnt+=1
        total+=int(i==0)
    print('PASS four equations, corner checks',cnt,'full decodes',32 if full else 0)
    return total
def exercise(full):
    assert src['prove']()
    old,mobile=src['metrics']()
    total=0
    for N,B in ((188,Q(1,3)),(189,Q(1,3))):
        total+=metrics(N,B,full)
    star=unit(0)
    bar=sample['bar']
    examples=[
       (188,1,B0),(188,1,Q(1,7)),(188,1,Q(983,1031)),(189,1,Q(253,265)),
       (188,1,Q(1,7)+Q(1,10**18)),(189,1,Q(1,7)+Q(1,10**24)),
       (188,2,Q(17,4)),(189,2,Q(35,8)),(188,3,Q(9)),(189,3,Q(10)),
       (188,4,Q(13)),(189,5,Q(25)),(189,9,Q(85))]
    for N,d,B in examples:
        kind,R,(a,b)=parameters(N,d,B)
        if R:
            assert ch['admit'](d,R,ch['certificate'](d,R))
        if d<=3:
            rows=sample["design"](d,(bar,))[2][:4]
        else:
            row=[Q()]*len(sample['exponents'](d))
            row[0]=-Q(1,4)
            row[1]=Q(1)
            rows=(tuple(row),)
        qopts=(bar,star,unit(a),unit(b),tuple(Q(x,17)for x in (1,2,4,10)))
        pset=sample['verts']
        table={}
        for q in qopts:
            if (pset[0],q) in table:continue
            laws=[]
            for p in pset:
                obj,price=build(N,d,B,p,q,rows)
                v=verify_one(obj,p,q,full)
                if price==14:assert obj==build(N,d,B,p,q)[0]
                table[p,q]=v
                laws.append(v)
                total+=1
            changed=set().union(*(c['s']['distance'](x,y)for x,y in permutations(laws,2)))
            assert len(changed)==price and old<=changed<=old|mobile
            if q==bar:assert price==14
        assert any(len(c['s']['distance'](table[pset[0],q],table[pset[1],q]))>0 for q in qopts)
        for (p,q),(p1,q1) in permutations(table,2):
            dp,dq=src['tv'](p,p1),src['tv'](q,q1)
            if dp and dq and (p!=star or q1!=bar):continue
            diff=c['s']['distance'](table[p,q],table[p1,q1])
            v=max(diff.values(),default=Q())
            if not dq:assert v<=dp/7
            if not dp:assert v<=dq*B
            assert v<=max(dp,dq)*max(B,Q(1,7))
        z,letter=(167,0)if not kind else (172,0)
        for x in (Q(1,10**5),Q(1,10**16)):
            x1=src['chord'](star,a,x)
            x2=src['chord'](star,b,x)
            laws=[]
            for q in (x1,x2):
                obj,_=build(N,d,B,star,q,rows)
                l=verify_one(obj,star,q,full)
                laws.append(law(l[z],letter))
                total+=1
            v=radius(*laws)/x
            s=ch['z'](d,R,x)/x if kind else None
            h,free,w=params(N)
            expected=(12+free*s)/w if kind else B
            assert v==expected<=B,(v,expected,B)
        assert v>=B*(1-Q(1,10**11))
        print('PASS polynomial price 14 or 18',N,'actual',len(l),'degree',d,'B',B,'slope test',z,letter)
    assert total==440,total
    print('PASS degree instances',total,'decoded',total if full else 0)
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    modes=parser.add_mutually_exclusive_group()
    modes.add_argument('--all',action='store_true')
    modes.add_argument('--emit',nargs=5,metavar=('N','D','B','P','Q'))
    parser.add_argument('--known',action='append',type=sec['vector'])
    group=parser.add_mutually_exclusive_group()
    group.add_argument('--hidden',action='store_true')
    group.add_argument('--four',action='store_true')
    args=parser.parse_args()
    if not args.emit:
        if args.known or args.hidden or args.four:parser.error('expected --emit')
        exercise(args.all)
        return
    n,d,b,p,q=args.emit
    try:
        N,D,B=int(n),int(d),Q(b)
        kind,R,_=parameters(N,D,B)
        if R:assert ch['admit'](D,R,ch['certificate'](D,R))
        p,q=map(sec['vector'],(p,q))
        S=tuple(args.known or ())
        basis=sample["coefficients"](D,S,args.hidden or args.four)
        if args.four:basis=sample["design"](D,S or (unit(0),))[2][:4]
        obj,price=build(N,D,B,p,q,basis)
        with redirect_stdout(sys.stderr):
            labels=verify_one(obj,p,q,True)
            print('PASS degree activations',price,'width',len(labels),'degree <=',D,'Lp Lq L',Q(1,7),B,max(B,Q(1,7)))
        sys.stdout.buffer.write(sec['normalize'](obj))
    except (ValueError,ZeroDivisionError,argparse.ArgumentTypeError)as e:parser.error(str(e))
if __name__=='__main__':main()
