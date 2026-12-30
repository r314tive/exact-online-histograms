"""Refit allowing seventh skip changes in four pivot pairs, with history means fixed."""
from fractions import Fraction as Q
import runpy,gzip,json,os,sys,ast,time
from pathlib import Path
from collections import Counter
wd=Path(__file__).resolve().parent
u=wd.parent
b=runpy.run_path(str(wd/'tri.py'))
env=b['env'];z=b['z'];g=b['initial'].__globals__
def solve(face):
    spdir=u/'ref-displaced/spectrum'
    src=(spdir/'tflex.py').read_text()
    src=src[src.index("sp=face['sp']"):src.index('for i,r in enumerate(aff):')]
    src=src.replace('range(188)','range(189)').replace('if not 162<=l<187 and', 'if l!=158 and not 162<=l<187 and')
    src=src.replace('for ab,allowed in sp.items():','''
extra={133,134,135,136,137,138,139,140,170,174,176,177}
Kvars={}
for s in sorted(extra):
    k0=sum(56*Q(x)for x in getrow(b[s],-1).values())
    Kvars[s]=len(names),k0
    names.append(('K',s,0))
for r in a:
 for x in A:
    mu=reach(r,x)
    eq=Counter()
    for s,w in mu.items():
        if s in Kvars:
            col,k0=Kvars[s];eq[col]+=w;eq[-1]-=w*k0
    if eq:eqs.append(dict(eq))
for ab,allowed in sp.items():''')
    src=src.replace('    if total:\n        assert free\n        row={-1:-total}', '''    if total or s in Kvars:
        row={-1:-total}
        if s in Kvars:
            col,k0=Kvars[s]
            sign=-1 if k==-1 else 1
            row[col]=Q(sign)
            row[-1]-=sign*k0''')
    s=(spdir/'flex.py').read_text()
    src+=s[s.index('def feasible('):s.index('    Path(__file__)')]
    current=dict(env,face=face,swap=b['swap'],initial=b['initial'])
    exec(compile(src,'k-fit','exec'),current)
    if current.get('x'):
        x=current['x']
        print('k changes',[(s,str(k),str(x[i]),str(x[i]-k))for s,(i,k)in current['Kvars'].items()if x[i]!=k])
        return current['out']
if __name__=='__main__':
    face=runpy.run_path(str(u/'common/rows.py'))
    for tx in sys.argv[1:]:
        t,x,y=map(Q,tx.split(','))
        print('TRY',t,x,y,flush=True)
        b['configure'](t);b['choose'](x,y)
        try:out=solve(face)
        except ValueError as ex:print('invalid',ex);continue
        if out:
            name=('kfit-'+str(t)+'-'+str(x)+'-'+str(y)).replace('/','_')
            b['save'](out,name)
            break
    print('spent',time.process_time())
