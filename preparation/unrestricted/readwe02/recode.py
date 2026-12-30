"""No linear solver. Direct residual pivots for all four 185 recodings in §7."""
from pathlib import Path
from collections import Counter
import sys,runpy,os,json,hashlib
if not __debug__:raise SystemExit('enable assertions')
W=Path(__file__).resolve().parent
env=runpy.run_path(str(W/'audit.py'))
for k in ('I','A','K','E','U','V','Y','audit','Z','Q','lo','word','add','fixed','mul','sub'):globals()[k]=env[k]
def unit(h):return tuple(int(i==h)for i in I)
def evalp(z,h):
    return {k:x for k,t in z.items()if (x:=(t[0]+t[int(h)],*t[5:]))!=(0,)*5}
def mass(row):
    x={sum(t[0]for(a,y),t in row.items()if a in '*-'+c)for c in A}
    assert len(x)==1
    return x.pop()
def normalized(row):
    m=mass(row);assert m>0
    assert all(v[0]+min(v[1:])>=0 for v in row.values())
    assert all(sum(v[1:])==0 for v in row.values())
    assert all(sum(v[t]for(a,y),v in row.items()if a in '*-'+c)==0 for c in A for t in range(1,5))
    return {k:mul(t,Q(1,m))for k,t in row.items()}
def recode(h,branch,label,route,D):
    # All rows are in probability units. Five entries give the centre and the q corrections.
    b={k:{x:mul(u,Q(1,D*D))for x,u in evalp(z,h).items()}for k,z in branch.items()}
    active=set(I)-{'1'}if h=='1'else {h}
    white=set(I)-active
    R=lambda i:(K[i]+1,I[int(i)%4])
    F=lambda row:{k:t for k,t in row.items()if k[0] in A}
    extra={('R',i):normalized(F(b[R(i)]))for i in I}
    assert all(mass(F(b[R(i)]))==Q(2,69)for i in I)
    for i in active:
        for j in white:
            assert h in (i,j)
            if h=='1':
                extra['W',i,j]={(t,U['1']if t==i else E(i,j)):(Q(1),0,0,0,0)for t in A}
            else:extra['W',i,j]=normalized(F(b[K[j],'*']))
    assert len(extra)==7 and all(fixed(t)for rr in extra.values()for t in rr.values())
    full={(K[i],'0')for i in I}|{(K[i]+1,'0')for i in I}|{(K[i],'*')if i in active else (K[i]+1,i)for i in I}
    assert len(full)==12
    atoms={j:normalized(evalp(label[j],h))for j in range(166)}|extra|{k:normalized(b[k])for k in full}
    assert len(atoms)==185 and sum(any(not fixed(v)for v in z.values())for z in atoms.values())==8
    # The 165 generators have triangular pivots in S, P, F in this order.
    pivots=[(j,('*',y))for j,y in enumerate(Y)]
    pivots.extend((j,next(iter(atoms[j])))for j in range(126,153))
    pivots.extend((('R',i),(i,U[i]))for i in I)
    pivots.extend((('W',i,j),(j if h!='1'else '0',E(i,j)))for i in sorted(active)for j in sorted(white))
    pivots.append((153,('2',U['0'])))
    pivots.extend((153+int(i),('0',U[i]))for i in I)
    assert len(pivots)==165
    todo={j for j,k in pivots}
    for l,k in pivots:
        assert {j for j in todo if k in atoms[j]}=={l},(l,k)
        todo.remove(l)
    assert not todo
    # Choose the marked free responses with explicit probability weights.
    assigned={}
    for i in I:
        for k in set(I)-{i}:assigned[K[i]+1,k]={('R',i):Q(2,69)}
        if i in active:assigned[K[i]+1,i]={('R',i):Q(1,46)}|{('W',i,j):Q(1,138)for j in white}
        else:assigned[K[i],'*']={('W',j,i):Q(4,123)for j in active}
    assert len(assigned)==16
    assert set(assigned).isdisjoint(full)
    for k,row in b.items():
        rr=dict(row);used={}
        def take(j,p):
            if not p:return
            assert p>0 and j not in used
            used[j]=p
            for key,x in atoms[j].items():
                t=sub(rr.get(key,(0,)*5),mul(x,p))
                assert t[0]+min(t[1:])>=0
                if any(t):rr[key]=t
                else:rr.pop(key,None)
        if k in full:take(k,mass(row))
        elif k in assigned:
            assert all(fixed(v)for v in rr.values())
            for j,p in assigned[k].items():take(j,p)
            for j,u in pivots:
                if isinstance(j,int) and u in rr:take(j,rr[u][0]/atoms[j][u][0])
            assigned[k]=used
        else:
            assert set(route[k])<=set(range(166))
            for j,t in route[k].items():
                assert not any(t[5:])
                take(j,Q(t[0]+t[int(h)],D))
        assert not rr
        assert sum(used.values())==mass(row)
    print('PASS p=e'+h,'165 triangular pivots, 16 explicit free splits + residuals nonnegative, 12 full responses, 1074 affine identities in q')
    return {str(k):{str(j):str(t)for j,t in r.items()} for k,r in sorted(assigned.items())}
if __name__=='__main__':
    D,L,T,rows=audit('one186',None)
    answers={h:recode(h,rows,L,T,D)for h in I}
    raw=json.dumps(answers,sort_keys=True,indent=2)+'\n'
    print('PASS recoding SHA256',hashlib.sha256(raw.encode()).hexdigest())
    assert raw.encode()==(W/'recoding.json').read_bytes()
