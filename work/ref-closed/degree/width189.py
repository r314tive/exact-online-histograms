"""Independent finite premises for an extra static label at width 189."""
from pathlib import Path
import contextlib, io, hashlib
here=Path(__file__).resolve()
print('verifier',hashlib.sha256(here.read_bytes()).hexdigest())
prev=here.parent/'verify.py'
assert hashlib.sha256(prev.read_bytes()).hexdigest()=='e716c896b3debb03d2e93fcf97d04fea62820080e2e0427cd871e0e6370a2ba6'
with contextlib.redirect_stdout(io.StringIO()) as archive189:
    __file__=str(prev)
    exec(compile(prev.read_bytes(),__file__,'exec'))
for j,s0 in enumerate(archive189.getvalue().splitlines(),1):
    if j in (1,2,3,4,5,6,7,8,13,32):print(s0)
def assignment(q,t):
    t=F(t)
    v={i:{} for i in I}
    v[2]={'0001':60*t,'0003':60*t,'0004':41*(1-t),
          '00034':108*t,'00014':108-79*t,'00013':108*(1-t)}
    for i in (1,3,4):
        v[i]['0002']=28+8*(q==2)+(1-t)*(-20 if i==1 else 10)
        for j in (1,3,4):
            if j!=i:v[i][T(j)]=42+12*(q==j)-v[2][T(j)]/2
        v[i][S(i,2)]=108-v[2][S(i,2)]
    v[1]['0003']-=10*(1-t)
    v[4]['0003']+=10*(1-t)
    a=totals[1]-sum(v[1].values())
    c=totals[3]-sum(v[3].values())
    v[1]['00024']=0
    v[1]['00023']=a
    v[3]['00024']=108
    v[3]['00012']=c-108
    v[4]['00023']=108-a
    v[4]['00012']=216-c
    return v
for q,t in product(I,(0,1)):
    dat=assignment(q,t)
    for i in I:
        assert set(dat[i])==set(row_atoms(i))
        assert sum(dat[i].values())==totals[i]
        assert sum(change(i,q,t).values())==0
        for j in I:
            if i==j: continue
            assert dat[i][S(i,j)]+dat[j][S(i,j)]==108
            assert 0<=dat[i][S(i,j)]<=108
            assert 0<=dat[i][T(j)]<=60+12*(q==j)
        for off,p in product((0,1),I):
            for key in row_atoms(i):
                for c in (A if len(key)==4 else [-1]):
                    assert min_slack(i,off,c,key,p,q,t)>=0
    for atom in set().union(*(set(d) for d in dat.values())):
        assert sum(change(i,q,t).get(atom,0) for i in I)==0
    for j in I:
        assert sum(dat[i][T(j)] for i in I if i!=j)==84+24*(j==q)
print('All 8 assignments at 4 p vertices, all 5 inputs: nonnegative, row and aggregate mass cancellation PASS')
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
        assert fixed==12 and tscale==228
        dx=diff(model(2,0,0,1,4,0),model(2,0,0,1,3,0))
        dt=diff(model(2,0,0,1,1,1),model(2,0,0,1,1,0))
        assert tv(dx)==12 and tv(dt)==228 and tv(plus(dx,dt))==240
        print('row2 c0 fixed q3 -> q4', {k:str(v) for k,v in sorted(dx.items())})
        print('row2 c0 increment t', {k:str(v) for k,v in sorted(dt.items())})
    else:
        assert fixed<=24 and tscale<=168
        assert F(fixed,scaled(i))+F(tscale,scaled(i))*((F(252,3)-12)/228)+F(1,500)<F(1,3)
        assert F(tscale*252,scaled(i)*228)<1
        assert F(7,270)+F(fixed,540)+F(tscale,540)*((F(252,3)-12)/228)+F(1,500)<F(1,3)
for i in (3,4):
    for off in (0,1):
        m=min(min_slack(i,off,c,key,p,q,t)
              for c,p,q,t,key in product(A,I,I,(0,1),('0001','0002')))
        print('minimum spare weighted reads',idx(i,off),str(m))
        assert m>=12
for c,q,t in product(A,I,(0,1)):
    x=model(2,0,c,1,q,t)
    assert min_slack(2,0,-1,'00014',1,q,t)>=29
    assert raw(172,c,add('0134',c),1,q)*324>=30
    assert raw(172,c,add('0013',c),1,q)*324>=13
    for y,m in [('00014',29),(add('0134',c),30),(add('0013',c),13)]:
        x[y]-=m
    assert min(x.values())>=0 and sum(x.values())==252
assert F(N7[33][0][172],K)==F(18,41) and len(S8)==188
assert F(18,41)*F(252,324)==F(14,41) and F(18,41)*F(72,324)==F(4,41)
print('Compression 172 -> 188, 252 remaining, N2 mass 14/41, 188 mass 4/41')
print('Degree interval through (228*K_D+12)/252: finite premises PASS')
print('Final CPU seconds', round(time.process_time()-started,3))
