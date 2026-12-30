"""Optional regeneration of seven disjoint rational expressions per coordinate."""
from pathlib import Path
from fractions import Fraction as Q
import runpy,json
if not __debug__:raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
env=runpy.run_path(str(here/'vary191.py'))
R={ab:r for ab,r in env['inspect'](1,1).items() if env['env']['pure'](r) and ab not in env['env']['B'].values()}
target=set.union(*env['env']['H'].values())
def span(rows,coords=tuple(sorted(target))):
    basis={}
    for ab,row in rows.items():
        v=dict(row);w={ab:Q(1)}
        while v:
            c=min(v)
            if c in basis:
                a,b=basis[c];x=-v[c]
                for z,add in [(v,a),(w,b)]:
                    for k,u in add.items():
                        z[k]=z.get(k,0)+x*u
                        if not z[k]: del z[k]
            else:
                x=v[c];basis[c]=({k:q/x for k,q in v.items()},{k:q/x for k,q in w.items()})
                break
    def show(c):
        missing={c:Q(1)};sol={}
        while missing:
            y=min(missing)
            if not y in basis:return None
            a,b=basis[y];x=missing[y]
            for z,add,s in [(missing,a,-x),(sol,b,x)]:
                for k,u in add.items():
                    z[k]=z.get(k,0)+s*u
                    if not z[k]:del z[k]
        return sol
    return {c:show(c) for c in coords},len(basis)

def generate():
    for k in sorted(target):
        chosen=set()
        records=[]
        for mode in ('local','full'):
            keys=sorted(R,key=lambda ab:(len(R[ab].keys()-target),len(R[ab])))
            rows={ab:R[ab] for ab in keys if ab not in chosen and (mode=='full' or R[ab].keys()<=target)}
            while len(records)<7:
                x=span(rows,[k])[0][k]
                if not x:break
                records.append([[*ab,str(x[ab])] for ab in sorted(x)])
                chosen.update(x)
                for ab in x:del rows[ab]
        assert len(records)==7
        yield [*k,records]
if __name__=='__main__':
    print(json.dumps(list(generate()),separators=(',',':')))
