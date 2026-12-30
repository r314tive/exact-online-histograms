"""Exact finite premises for enlarged degree intervals via prepared V and stored common masses.
Run from unrestricted with nice -n 15 python3 -IBS ref-upper-degree/lower.py.
All quantities in the added checks are rational. No simulation."""
from pathlib import Path
import contextlib, io, hashlib
here=Path(__file__).resolve()
print('verifier',hashlib.sha256(here.read_bytes()).hexdigest())
prev=here.parents[1]/'ref-closed/degree/verify.py'
assert hashlib.sha256(prev.read_bytes()).hexdigest()=='e716c896b3debb03d2e93fcf97d04fea62820080e2e0427cd871e0e6370a2ba6'
with contextlib.redirect_stdout(io.StringIO()) as archive189:
    __file__=str(prev)
    exec(compile(prev.read_bytes(),__file__,'exec'))
for j,s0 in enumerate(archive189.getvalue().splitlines(),1):
    if j in (1,2,3,4,5,6,7,8,13,32):print(s0)
assert os.nice(0)>=15 and __debug__
V='0013'
U='0134'
def assignment(q,t):
    t=F(t)
    v={i:{} for i in I}
    v[2]={'0001':60*t,'0003':(54-h)*(1-t)+h*t,
          '0004':h+(60-h)*t,'00034':108+(3*h-108)*t,
          '00014':108+(29-4*h-108)*t,'00013':108*t,V:13*t}
    v[4][V]=13*(1-t)
    for i in (1,3,4):
        v[i]['0002']=28+8*(q==2)+t*(-20 if i==1 else 10)*(1-4*h/29)
        for j in (1,3,4):
            if j!=i:v[i][T(j)]=42+12*(q==j)-v[2][T(j)]/2
        v[i][S(i,2)]=108-v[2][S(i,2)]
    a=totals[1]-sum(v[1].values())
    c=totals[3]-sum(v[3].values())
    v[1]['00024']=0
    v[1]['00023']=a
    v[3]['00024']=108
    v[3]['00012']=c-108
    v[4]['00023']=108-a
    v[4]['00012']=216-c
    return v
original_av=av
def av(i,q,p=1):
    a=original_av(i,q,p)
    if i==2:a[V]=13
    if i==4:a[V]=0
    return a
assert F(N7[33][0][172],K)==F(18,41) and len(S8)==188
for l,parts in [(137,{U:1}),(13,{'00034':F(3,5),'0003':F(1,5),'0004':F(1,5)})]:
    assert l not in Pall and l not in Qall
    assert {y:F(x,D)for y,x in S8[l][-1].items()}=={k:v for k,v in parts.items()if len(k)==5}
    for c in A:
        assert {y:F(x,D)for y,x in S8[l][c].items()}=={add(k,c):v for k,v in parts.items()if len(k)==4}
for n,h in [(188,F(29,4)),(189,F(0))]:
    a=270-5*h-(29-4*h)
    den=a+24
    print('Width',n,'free',a,'denominator',den,'B(1)',(a+12)/den)
    parts={U:30,'00034':3*h,'0003':h,'0004':h,'00014':29-4*h}
    routes={172:den,137:30,13:5*h,188:29-4*h}
    tr={l:F(18,41)*v/324 for l,v in routes.items()if v}
    print('new probabilities', {l:str(w)for l,w in tr.items()})
    assert sum(tr.values())==F(18,41) and max(tr)<n
    for q,t in product(I,(0,1)):
        dat=assignment(q,t)
        for i in I:
            assert set(dat[i])==set(av(i,q))
            assert sum(dat[i].values())==totals[i]+13*(i==2)
            assert sum(change(i,q,t).values())==0
            for j in I:
                if i==j: continue
                assert dat[i][S(i,j)]+dat[j][S(i,j)]==108
                assert 0<=dat[i][S(i,j)]<=108
                assert 0<=dat[i][T(j)]<=60+12*(q==j)
            for off,p in product((0,1),I):
                for key in dat[i]:
                    for c in (A if len(key)==4 else [-1]):
                        assert min_slack(i,off,c,key,p,q,t)>=0
        for atom in set().union(*(set(d)for d in dat.values())):
            assert sum(change(i,q,t).get(atom,0)for i in I)==0
        for j in I:
            assert sum(dat[i][T(j)] for i in I if i!=j)==84+24*(j==q)
        for c,p in product(A,I):
            x=model(2,0,c,p,q,t)
            for k,v in parts.items():
                slot=c if len(k)==4 else -1
                y=add(k,c) if slot==c else k
                assert raw(172,slot,y,p,q)*324+change(2,q,t).get(k,0)>=v
                x[y]-=v
            assert min(x.values())>=0 and sum(x.values())==den
    print('Rows, complementary preparations, static contributions, products: PASS')
    for i in I:
        fixed=max(tv(diff(model(i,0,c,1,q,0),model(i,0,c,1,r,0)))
                  for c in A for q,r in choose(I,2))
        tscale=max(tv(diff(model(i,0,c,1,q,1),model(i,0,c,1,q,0)))
                  for c in A for q in I)
        print('scaled slopes i',i,'fixed q',str(fixed),'t',str(tscale))
        for c in A:
            dt=diff(model(i,0,c,1,1,1),model(i,0,c,1,1,0))
            for off,q,p in product((0,1),I,I):
                assert diff(model(i,off,c,p,q,1),model(i,off,c,p,q,0))==scalevec(dt,(-1)**off)
                assert diff(model(i,off,c,p,q,0),model(i,off,c,p,1,0))==scalevec(diff(model(i,0,c,1,q,0),model(i,0,c,1,1,0)),(-1)**off)
        if i==2:
            assert fixed==12 and tscale==a
            dx=diff(model(2,0,0,1,3,0),model(2,0,0,1,4,0))
            dt=diff(model(2,0,0,1,1,1),model(2,0,0,1,1,0))
            assert tv(dx)==12 and tv(dt)==a and tv(plus(dx,dt))==a+12
            print('row2 c0 fixed q4 -> q3', {k:str(v) for k,v in sorted(dx.items())})
            print('row2 c0 increment t', {k:str(v) for k,v in sorted(dt.items())})
        else:
            assert F(fixed,scaled(i))+F(tscale,scaled(i))*((den/3-12)/a)+F(1,500)<F(1,3)
            assert tscale*den < scaled(i)*a
            assert F(7,270)+F(fixed,540)+F(tscale,540)*((den/3-12)/a)+F(1,500)<F(1,3)
    for i in (3,4):
        for off in (0,1):
            m=min(min_slack(i,off,c,key,p,q,t)
                  for c,p,q,t,key in product(A,I,I,(0,1),('0001','0002')))
            print('minimum spare weighted reads',idx(i,off),str(m))
            assert m>=12
    print('Finite checks for width',n,'PASS')
print('Final CPU seconds', round(time.process_time()-started,3))
