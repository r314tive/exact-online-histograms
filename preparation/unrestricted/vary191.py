from pathlib import Path
from collections import Counter
import runpy
here=Path(__file__).resolve().parent
env=runpy.run_path(str(here/'routing_lower.py'))
for name in 'section fam decode split mix I C SK'.split():globals()[name]=env[name]
g=runpy.run_path(str(here/'critique30'/'replay.py'))
doc,axes=fam['family']('affine191')
def inspect(a,b):
    _,middle,final=section['lift'](doc,axes,section['unit'](a),section['unit'](b))['layers']
    laws=[split(decode(row,'',191)) for row in final]
    branches={}
    for i,r in enumerate(middle):
        paths=decode(r,'next_',191)
        for c in (SK,*C):
            wt={k:x for (d,k),x in paths.items() if d==c}
            if wt:branches[i,c]=mix(wt,laws)
    return branches
if __name__=='__main__':
    r=[inspect(1,b) for b in I]
    vary={k for k in r[0] if any(t[k]!=r[0][k]for t in r[1:])}
    print('all different',len(vary),sorted(vary))
    for s in 'MNPBR':
        for i in I:
            a=g[s](i);rows=[d[a]for d in r]
            nz={k for t in rows for k in t if any(d[k]!=rows[0][k]for d in rows)}
            print(s,i,a,'changing',[(key,tuple(str(56*t[key]) for t in rows)) for key in sorted(nz)])
