"""D3 construction for epsilon from 3/10 through the algebraic endpoint.
Use --emit D for a rational parameter D. No search needed.
"""
from pathlib import Path
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, combinations_with_replacement
from contextlib import redirect_stdout, nullcontext
from copy import deepcopy
from math import comb
import os,runpy,sys,json,gzip
from hashlib import sha256
assert __debug__
wd=Path(__file__).resolve().parent
arc=runpy.run_path(str(wd.parent/'limit188'/'arc.py'))
import argparse
def ordered_field():
    source=(wd.parent/'read-wide8'/'quadratic.py').read_text().split('H=Q(161,1)/44')[0]
    source=source.replace('65521','916369').replace('255**2<M<256**2','957**2<M<958**2')
    field={}
    exec(compile(source,'quadratic-916369','exec'),field)
    return field['Q']
K=ordered_field()
cut=K(1175,1)/208
assert 104*cut**2-1175*cut+1116==0
ranges={'wide':(Q(132,13),Q(10251305,10**6))}
args=argparse.ArgumentParser()
args.add_argument('--name',choices=list(ranges),default='wide')
args.add_argument('--emit',type=Q)
options=args.parse_args()if __name__=='__main__'else args.parse_args([])
name=options.name
lo,hi=ranges[name]
s0=lo
end=cut if name=='wide' else hi
assert 10<lo<hi<=end<11
N=8
nodes=[lo+(hi-lo)*i/N for i in range(N+1)]
zero=arc['zero']
def d(s):return s*(7*s-64)/(s-4)
def D(s):return s
def qD(s):return (135+d(s)-4*s)/6
def weight(s):return qD(s)
def B(s):return s*(s-4)**3*qD(s)
def H(s):return s*(s-4)**2*qD(s)
def Z(s):return B(s)*(s-4)
def mass(i,s):
    if i==170:return (4*s-d(s))/3
    if i==185:return (2*s+d(s))/3
    if i==182:return Q(75,2)-mass(185,s)
    if i==167:return Q(75,2)-d(s)+Q(13,20)
    if i in (175,180):return d(s)
    if i in (172,177):return Q(75,2)-d(s)
    if i==168:return 45-weight(s)
    return Q(1)
def expense(i,s):return H(s) if i>=186 else B(s)*mass(i,s)
for z in [s0,end]:
    assert 7*z*z-(64+d(z))*z+4*d(z)==0
    assert 45-weight(z)>=Q(75,2)-d(z)>0
assert d(s0)==Q(759,65) and 2*d(s0)/s0-2==Q(3,10)
assert d(cut)==K(8531,-2)/520 and 2*d(cut)/cut-2==K(2949,-3)/160
assert 2/cut==K(1175,-1)/1116 and 32*cut+40*d(cut)==837
def blend(s):
    t=(s-lo)/(hi-lo)
    return tuple(comb(N,i)*t**i*(1-t)**(N-i)for i in range(N+1))
def invert():
    a=[[*blend(s),*[Q(i==j)for j in range(N+1)]]for i,s in enumerate(nodes)]
    for i in range(N+1):
        a[i]=[x/a[i][i]for x in a[i]]
        for j in range(N+1):
            if i!=j:a[j]=[y-a[j][i]*x for x,y in zip(a[i],a[j],strict=True)]
    assert all(v[:N+1]==[Q(i==j)for j in range(N+1)]for i,v in enumerate(a))
    return tuple(tuple(v[N+1:]) for v in a)
inv=invert()
def dot(x,y):return sum(u*v for u,v in zip(x,y,strict=True))
@cache
def control(vals):return tuple(dot(row,vals)for row in inv)
t=(end-lo)/(hi-lo)
extend=tuple(tuple(comb(i,j)*t**j*(1-t)**(i-j) for j in range(i+1))for i in range(N+1))
@cache
def restricted(vals):
    if name!='wide' or not any(vals):return vals
    return tuple(dot(row,vals[:i+1])for i,row in enumerate(extend))
def co(vals):return control(tuple(vals))
def degree(a,n):
    for k in range(n+1):a=tuple(y-x for x,y in zip(a,a[1:]))
    return not any(a)
def certify():
    data=[]
    # Each expression below is a polynomial of degree at most two.
    for test in (lambda t:(t-4)*mass(185,t), lambda t:(t-4)*(d(t)-mass(185,t)),
                 lambda t:(t-4)*(d(t)-mass(170,t)-Q(13,20)),
                 lambda t:(t-4)*(4*t-3*d(t)/2-Q(45,2)+Q(13,20)),
                 lambda t: (t-4)*qD(t),lambda t:(t-4)*(4*t-d(t)), lambda t: (t-4)*(Q(75,2)-d(t)),lambda t:(t-4)*(Q(15,2)+d(t)-qD(t))):
        vv=co(map(test,nodes))
        assert min(restricted(vv))>0 and degree(vv,2)
    print("PASS denominator and q-weight certificates on",lo,end,"d",d(lo),d(end))
    for i in range(N+1):
        path=wd/(name+'-'+str(i)+'.json.gz')
        raw=gzip.decompress(path.read_bytes())
        print(sha256(raw).hexdigest(),path.name)
        data.append(arc['decode'](*json.loads(raw)))
    for doc,cols,laws in data:
        assert doc['layers'][0]==data[0][0]['layers'][0]
        assert all((u['read'],u['skip'])==(v['read'],v['skip'])for u,v in zip(doc['layers'][1],data[0][0]['layers'][1],strict=True))
    transitions=[]; laws=[]; achieved=[]; moved=[]
    for i in range(188):
        tt=[cols[i]for _,cols,_ in data]
        xx=[rows[i]for _,_,rows in data]
        T={}
        for key in set.union(*(set(t)for t in tt)):
            v=[t.get(key,0)for t in tt]
            if 166<=i<=185:assert len({a/mass(i,s)for a,s in zip(v,nodes)})==1
            T[key]=co(a*Z(s)for a,s in zip(v,nodes))
            assert min(restricted(T[key]))>=0,(i,key,min(restricted(T[key])))
        assert all(sum(restricted(row)[k]for row in T.values())>0 for k in (0,N))
        transitions.append(T)
        if i<166:
            assert all(x==xx[0]for x in xx)
            laws.append(None)
            continue
        X={};Y={}
        for key in set.union(*(set(x)for x in xx)):
            vals=[x.get(key,zero)for x in xx]
            poly=[co(expense(i,s)*v[j]for s,v in zip(nodes,vals))for j in range(9)]
            if i>=186:assert all(degree(a,4)for a in poly)
            X[key]=tuple(poly)
            Y[key]=tuple(zip(*(restricted(v)for v in poly),strict=True))
            assert all(arc['le'](zero,v)for v in Y[key]),(i,key)
        laws.append(X)
        for v in combinations_with_replacement(range(5),4):
            rows=[Y.get((c,arc['combo'](v,c)),(zero,)*(N+1))for c in range(5)]
            winner=min(rows,key=lambda a:sum(r[0]for r in a))
            assert all(arc['le'](a,b)for row in rows for a,b in zip(winner,row,strict=True)),(i,v)
        qlabel=i in {167,168,172,173,177,178,182,183}
        def bound(s):
            if not qlabel:return expense(i,s)*2/D(s)
            if i in (173,178,183):return expense(i,s)/60
            return 3*B(s)/4
        allowed=restricted(co(map(bound,nodes)))
        movers=range(5,9) if qlabel else range(1,5)
        for v in Y.values():
            assert all(not any(w[1:5]if qlabel else w[5:])for w in v)
        attaining=False; moving=False
        for c in range(5):
            support={j for b,j in Y if b in (-1,c)}
            signals={ab:[] for ab in combinations(movers,2)}
            for k,ub in enumerate(allowed):
                obs=[arc['plus'](Y.get((-1,j),(zero,)*(N+1))[k],Y.get((c,j),(zero,)*(N+1))[k])for j in support]
                for a,b in combinations(movers,2):
                    tv=sum(abs(v[a]-v[b])for v in obs)/2
                    assert tv<=ub,(i,c,k,a,b,tv,ub)
                    signals[a,b].append(tuple(v[a]-v[b] for v in obs))
            for signals_ab in signals.values():
                columns=list(zip(*signals_ab,strict=True))
                if any(min(col)>0 or max(col)<0 for col in columns):moving=True
                if all(min(col)>=0 or max(col)<=0 for col in columns):
                    if all(sum(map(abs,row))/2==bound for row,bound in zip(signals_ab,allowed,strict=True)):attaining=True
        if moving:moved.append(i)
        if attaining:achieved.append(i)
    assert moved==list(range(166,188))
    assert {170,172,175,177,180,185,186,187}<=set(achieved)
    print('PASS 14 p movers, 8 q movers and exact TV on the entire interval, tight scaled labels',achieved)
    print('PASS 188 positive columns, nonnegative controls through [s0,end] with positive denominators, mass ratios, pair degrees, minima and all TV bounds')
    return data,transitions,laws
def build(s,cert):
    data,transitions,laws=cert
    assert s0<=s<=end
    b=blend(s)
    doc=deepcopy(data[0][0])
    _,m,L=doc['layers']
    for x in m:
        x['next_skip']={}
        x['next_read']=[{}for _ in range(5)]
    axes=[]
    for i,T in enumerate(transitions):
        for (u,c),v in sorted(T.items()):
            w=dot(b,v)/Z(s)
            if w:(m[u]['next_skip']if c<0 else m[u]['next_read'][c])[str(i)]=str(w)
        if laws[i] is None:continue
        L[i]={'skip':{},'read':[{}for _ in range(5)]}
        for (c,j),v in sorted(laws[i].items()):
            x=tuple(dot(b,w)/expense(i,s)for w in v)
            if x[0]:(L[i]['skip']if c<0 else L[i]['read'][c])[str(j)]=str(x[0])
            if any(x[1:]):axes.append([1,i,c,j,*map(str,x[1:])])
    if s in nodes:assert arc['decode'](doc,axes)==data[nodes.index(s)]
    return doc,axes
def verify_cut(cert):
    loc=wd.parent/'read-wide8'/'check.py'
    source=loc.read_text().replace("qd=runpy.run_path(str(wd/'quadratic.py'))","qd={'Q':K,'H':cut}")
    field={'__file__':str(loc),'__name__':'check-cut','K':K,'cut':cut}
    exec(compile(source,'read-wide8/check-adapted-916369','exec'),field)
    check=field['verifier']()
    doc,axes=build(cut,cert)
    lp,lq=2/cut,3/(150-4*d(cut))
    print('BEGIN exact endpoint Q(sqrt(916369)) D',cut,'d',d(cut),'Lp',lp,'Lq',lq,flush=True)
    check(doc,axes,lp,lq)
    file=wd/'wide-endpoint.json.gz'
    data=(json.dumps([doc,axes],sort_keys=True,separators=(',',':'))+'\n').encode()
    assert file.is_file()
    assert gzip.decompress(file.read_bytes())==data
    print('PASS algebraic endpoint uncompressed SHA256',sha256(data).hexdigest())
if __name__=='__main__':
    emit=options.emit is not None
    with redirect_stdout(sys.stderr)if emit else nullcontext():
        cert=certify()
        verify=runpy.run_path(str(wd.parent/'read-joint89'/'verify.py'))['verify']
        tests=[options.emit] if emit else sorted(set(nodes)|{lo+(hi-lo)*i/16 for i in (1,3,5,7,9)})
        if not emit:assert len(tests)==14
        for s in tests:
            print('BEGIN s',s,'d',d(s),'D',D(s),'Lp',2/D(s),'Lq',3/(150-4*d(s)),flush=True)
            doc,axes=build(s,cert)
            verify(doc,axes,2/D(s),3/(150-4*d(s)))
        print('PASS exact tests',len(tests),flush=True)
        if name=='wide' and not emit:verify_cut(cert)
    if emit:print(json.dumps([doc,axes],sort_keys=True,separators=(',',':')))




