"""Pure-148 and no-worsening checks independent of earlier manuscripts."""
from pathlib import Path
import runpy, os, sys
from math import lcm,factorial,prod
if not __debug__:raise SystemExit('enable assertions')
W=Path(__file__).resolve().parent
env=runpy.run_path(str(W/'audit.py'))
for k in ('I','A','K','E','U','V','Y','Z','Q','lo','word','add','fixed','mul','sub','base','read','Lrows','mix','checked','put','profile','singleton','c','select'):globals()[k]=env[k]
def points(doc,pure=False):
    D=lcm(2016,*(Q(t).denominator for layer in doc['layers']for r in layer for k,v in r.items()for m in ([v]if 'skip'in k else v)for t in m.values()))
    (first,middle,last),(T0,T1,_),qh,ph,moving=Lrows(doc,[],D)
    assert doc['layers'][0]==base['layers'][0]
    rows={a:mix(last,t)for a,t in T1.items()}
    pu={j for j,t in last.items()if ('*',A)not in t and all(k[0]not in A for k in t)}
    if pure:
        used={k for k,t in T1.items()if t and set(t)<=pu}
        assert len(last)==271 and pu==set(range(148)) and len(used)==926
        assert sum(bool(t) for t in T1.values())==1049
        assert set.union(*(set(T1[k])for k in used))==pu
        print('148 pure labels, 926 branches with only pure labels, 123 other nonempty branches')
    total=0;mismatch=[];diff={};worse=0;peak=0;proof={}
    for idx,h in enumerate(Y):
        assert checked(h,first[idx],D)==Z
        n=5*120//prod(factorial(h.count(c1))for c1 in A)
        for a in A:
            mu=dict(T0[idx,'*'])
            for j,v in T0[idx,a].items():put(mu,j,v)
            assert checked(h+a,mix(middle,mu),D**2)==Z
            for b in A:
                out={}
                for j,u in mu.items():
                    for tag in ('*',b):
                        for k,v in rows[j,tag].items():put(out,k,mul(v,u[0]))
                loss=checked(h+a+b,out,D**3)
                assert fixed(loss)
                actual=Q(loss[0],D**3)
                total+=actual*n;peak=max(peak,actual)
                p=profile(h+a,b,None)
                if pure:
                    assert actual==Q(p[0],2016)
                else:
                    assert actual*2016>=p[0]+max(p[5:]),(h,a,b,actual,p)
                    if actual*2016>p[0]:worse+=n
                    if h.startswith('000')and len(set(h+a))==4 and (h+a).count('0')==3 and b!='0':
                        i,=[m for m in I if m not in h+a]
                        if b!=i and actual*2016==p[0]:proof.setdefault(i,(h+a+b,actual*336))
    print('PASS 126+630+3150 joint laws, earlier deficits 0, mean',total/5**8,'peak',peak)
    assert peak==Q(17,252)and total/5**8==Q(48 if pure else 54,15625)
    if not pure:
        print('PASS uniform p never worse for any q, strictly better at uniform q on',worse,'ordered words')
        print('No-worsening examples for t=3 and b not in {0,i}',proof)
        assert len(proof)==4 and all(v[1]==5 for v in proof.values())
if __name__=='__main__':
    points(base)
    points(read(W.parent/'pure-review'/'machine-pure148-total271.json'),True)
