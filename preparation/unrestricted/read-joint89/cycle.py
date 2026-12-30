"""A nonlinear optimal decoder with exactly the same corner laws.
Use the affine envelopes +/- p_1/4 to prove the Lipschitz bound.
"""
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from collections import Counter
import os,json,runpy,sys
if not __debug__:
    raise SystemExit('use python3 -IBS cycle.py')
here=Path(__file__).resolve().parent
proof=runpy.run_path(str(here/'verify.py'))
sec=runpy.run_path(str(here.parents[1]/'constrained/section.py'))
at={y:i for i,y in enumerate(combinations_with_replacement(range(5),5))}
def transfer(d):
    result=Counter()
    for i,j in ((2,3),(3,4),(4,2)):
        v=(0,0,1,9-i-j)
        for k,sign in ((i,1),(j,-1)):
            D=165+5*k
            for l,w in ((D,1/d),(D-1,Q(1,45)),(D-4,Q(-1,24))):
                for c in range(5):
                    y=at[tuple(sorted(v+(c,)))]
                    result[1,l,c,y]+=w*sign
    assert len(result)==90
    return result

def moved(doc,axes,tau,value):
    from copy import deepcopy
    out=deepcopy(doc)
    for k,s in tau.items():
        row=sec['where'](out,k)
        name=str(k[-1])
        w=Q(row.get(name,0))+value*s
        assert w>=0
        if w:row[name]=str(w)
        else:row.pop(name,None)
    return out

def envelope(doc,axes,tau,sign):
    r=moved(doc,axes,tau,sign*Q(1,16))
    b={}
    for k in axes.keys()|tau.keys():
        z=list(axes.get(k,(Q(),)*8))
        for t in range(4):z[t]+=sign*tau[k]*(int(t==0)-Q(1,4))/4
        if any(z):b[k]=tuple(z)
    return r,b
def run():
    for name,d,pmax,qmax in [('../joint188/joint188',Q(9,2),Q(2,3),Q(1,44)),
                             ('left189',Q(4),Q(3,4),Q(3,134)),
                             ('half189',Q(9,2),Q(1,2),Q(1,44))]:
        print('BEGIN',name,d)
        doc=proof['read'](here/(name+'.json'))
        axes={tuple(k[:4]):tuple(map(Q,k[4:]))for k in proof['read'](here/(name+'-axes.json'))}
        tau=transfer(d)
        for sign in (-1,1):
            print('sign',sign)
            r,b=envelope(doc,axes,tau,sign)
            assert r['layers'][:2]==doc['layers'][:2]
            proof['verify'](r,[[*k,*map(str,z)]for k,z in b.items()],pmax,qmax)
        p=sec['vector']('1/2,1/3,1/9,1/18')
        q=sec['vector']('1/13,6/13,5/13,1/13')
        affine=sec['lift'](doc,axes,p,q)
        curve=moved(affine,axes,tau,p[0]*(1-p[0])/4)
        assert affine!=curve and affine['layers'][:2]==curve['layers'][:2]
        sec['verify'](sec['normalize'](curve),p,q,len(doc['layers'][2]))
        print('PASS two envelopes and one distinct nonlinear midpoint',name)
if __name__=='__main__':run()
