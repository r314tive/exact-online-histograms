"""Stationary refit permitting arbitrary unnormalised skip/prepare parts for diagonal labels."""
from fractions import Fraction as Q
import runpy,gzip,json,os,sys,ast,time
from pathlib import Path
from collections import Counter
wd=Path(__file__).resolve().parent
u=wd.parent
b=runpy.run_path(str(wd/'tri.py'))
env=b['env']
def solve(face):
    spdir=u/'ref-displaced/spectrum'
    src=(spdir/'tflex.py').read_text()
    src=src[src.index("sp=face['sp']"):src.index('for i,r in enumerate(aff):')]
    src=src.replace('range(188)','range(189)').replace('if not 162<=l<187 and', 'if l!=158 and not 162<=l<187 and')
    src=src.replace('            if len(old)==5:', '            if len(old)==5:')
    src=src.replace('for ab,allowed in sp.items():','''
di={};diMass={}
for l in range(162,166):
    z=set.intersection(*(sp[s,h]for s,r in enumerate(b)for h in range(-1,5)if str(l)in getrow(r,h)))
    var=di[l]={}
    for t,v in sorted(z):
        if t<0:
            var[t,v]=len(names)
            names.append(('D',l,(t,v)))
    diMass[l]=len(names)
    names.append(('L',l,0))
    eqs.append({-1:Q(4,31),diMass[l]:-1}|{j:1 for j in var.values()})
    print('diag',l,var)
for ab,allowed in sp.items():''')
    src=src.replace('    if total:\n        assert free\n        row={-1:-total}', '''    if total or any(int(i) in di for i in old):
        row={-1:-total}
        for ll,x in old.items():
            l0=int(ll)
            if l0 in di:
                row[-1]-=56*Q(x)
                row[diMass[l0]]=56*Q(x)''')
    src=src.replace('        if 162<=l<187:\n            for tv,y in f[l].items():', '''        if 162<=l<187:
            if l in di:
                for tv,j in di[l].items():S[tv][j]+=56*Q(x)
            for tv,y in f[l].items():
                if l in di and tv[0]<0:continue''')
    s=(spdir/'flex.py').read_text()
    src+=s[s.index('def feasible('):s.index('    Path(__file__)')]
    current=dict(env,face=face,swap=b['swap'],initial=b['initial'])
    exec(compile(src,'diag-fit','exec'),current)
    if current.get('x'):return current['out']
if __name__=='__main__':
    face=runpy.run_path(str(u/'common/rows.py'))
    for tx in sys.argv[1:]:
        t,x,y=map(Q,tx.split(','))
        print('TRY',t,x,y,flush=True)
        b['configure'](t)
        b['choose'](x,y)
        try:out=solve(face)
        except ValueError as ex:print('invalid',ex);continue
        if out:
            name=('diag-'+str(t)+'-'+str(x)+'-'+str(y)).replace('/','_')
            b['save'](out,name)
            break
    print('spent',time.process_time())
