"""Construct common transitions at minimum response price.

Default: free branches, no width cap. Use --prescribed N to require the
uniform190 branch laws with a width cap. This is a different problem.
An emitted machine is written alone to standard output.
"""
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations
from collections import Counter
from contextlib import redirect_stdout
import argparse, sys, json, runpy
if not __debug__: raise RuntimeError("Enable assertions")
U=Path(__file__).resolve().parents[1]
C=runpy.run_path(str(U/"search186"/"uniform.py"))
for key in ('env tools sec A I V k T L central axes make valid encode decode '
            'dist tv output constants bar unit').split():
    globals()[key]=C[key]
oldparts=C['U']
rest=env['rest']
one=runpy.run_path(str(U/"common"/"one_good.py"))
def profile_stats(P):
    marks=env['summary'](P)
    u,v,w=marks
    theta=sum(w.values())/8
    G=tuple(i for i in I if all(v[env['e'](i,j)]+sum(u[k]for k in rest(i,j))>=2 for j in rest(i)))
    return G,theta,marks
def ideal(P,eps,width):
    if width<190: raise ValueError("the prescribed table needs at least 190 labels")
    g=len(profile_stats(P)[0]) if len(set(P))>1 else 0
    return (max(12-g,202-width)if len(set(P))>1 else 0)+8*eps
def weights(P,selected):
    H={}
    for i in selected:
        row=Counter({(c,oldparts[i]):Q(1,2)for c in [0,i]})
        for c in rest(i):
            limits={j:(Q(),2*min(p[j-1]+(p[i-1] if j==c else 0)for p in P))for j in rest(i)}
            for j,t in env['within'](limits,Q(1,2)).items():
                if t:row[c,V(i,j)]=t
        assert C['mass'](row)==Q(1,2)
        H[i]=row
    return H
def smaller(P,marks,first):
    # The alternative optimal pattern at first price 8 has a different
    # list of frozen rows. It is not a variation/envelope.py certificate.
    if first!=8:return None
    u,v,w=marks
    oscillation={i:8-u[i]-w[i]for i in I}
    targets=[i for i in I if oscillation[i]>3]
    if len(targets)!=1:return None
    t,=targets
    for h in rest(t):
        if oscillation[h]or u[h]+2*(8-sum(u.values()))>8:continue
        group=tuple(sorted([h,t]))
        keys,tags,rows=env["system"](*marks,group,(h,))
        sol,neg=env['feasible'](len(keys),rows)
        env['verify'](len(keys),rows,sol,neg)
        assert sol is not None
        doc=dict(p=dict(fixed=str(h),group=env['name'](group),solution=list(map(str,sol))))
        z,ori,_=tools['choose'](P,doc,env)
        active,good=env['check_family'](P,ori)
        assert active==set(rest(h))and good==set(group)
        assert all(y[k]>=x for k,x in z.items()for _,y in ori)
        H,_,_=constants(doc)
        assert set(H)=={t}
        return ori,H,(h,)
    return None
def check_prescribed(laws,tr,p,q):
    # Compare all the unnormalised branch laws, including preparation.
    # An unmodified term need only be decoded once.
    data=sec['lift'](central,axes,p,q)
    reference={i:decode(o)for i,o in enumerate(data['layers'][2])}
    assert set(T)==set(tr)
    changed={i for i,l in reference.items()if laws[i]!=l}
    for key,row in T.items():
        new=tr[key]
        if row==new and not changed.intersection(row): continue
        def mix(coeff,labels):return C['combine'](*[(w,labels[j])for j,w in coeff.items()])
        assert mix(row,reference)==mix(new,laws),key

def construct(points,width=None,indices=None,document=None,strict=True):
    """Return exact example bytes and a compact summary. Passing no indices
    checks every machine. Empty indices are for structural checks only."""
    P=[p for p,q in points]
    if not P: raise ValueError("empty family")
    distinct=len(set(P))>1
    eps=int(len({q for p,q in points})>1)
    G,theta,marks=profile_stats(P)
    selected=range(len(P)) if indices is None else tuple(indices)
    if not all(type(j)==int and 0<=j<len(P) for j in selected):
        raise ValueError("example outside the list")
    fixed=()
    model=None
    H={}
    if width is not None:
        if document is not None:raise ValueError("free certificate in prescribed mode")
        price=ideal(P,eps,width)
        H=weights(P,G[:min(width-190,len(G))]if distinct else ())
        bound=Q(1,3)if H else Q(3,10)if distinct else Q(7,65)
        method="prescribed"
        ys=[tools['stars'](p)for p in P]
    else:
        doc=env["certificate"](points)if document is None else document
        price,_=env["check"](points,doc)
        first=price-8*eps
        if theta<Q(3,4):
            good=any(one['test'](i,marks)for i in I)
            assert first==12-int(good)
        if not distinct:
            model=runpy.run_path(str(U/"terminal-exact"/"witness.py"))
            witness=model['Witness']()
            method="individual"
            bound=Q(6,25)
        else:
            brief=smaller(P,marks,first)
            if brief is not None:
                ori,H,fixed=brief
                method="single split"
                bound=Q(16,27)
            elif first==12-len(G):
                H=weights(P,G)
                ori=[({f:p[f[0]-1]+p[f[1]-1]for f in env['E']},tools['stars'](p))for p in P]
                method="star"
                bound=Q(1,3)if H else Q(3,10)
            else:
                z,ori,scaled=tools['choose'](P,doc,env)
                assert all(y[k]>=x for k,x in z.items()for _,y in ori)
                H,_,_=constants(scaled)
                fixed=env['parse_name'](doc['p']['fixed'])
                method="rebalanced" if fixed else "oriented"
                bound=Q(16,27)if fixed else Q(2,3)
            active,qualified=env["check_family"](P,ori)
            assert active==set(I)-set(fixed)and qualified==set(H)|set(fixed)
            ys=[y for _,y in ori]
    allsig=[]
    variable=set()
    examples={}
    common=None
    for pos,(p,q) in enumerate(points):
        if model:
            data,n=witness.make(p,q)
            laws={i:decode(o)for i,o in enumerate(data['layers'][2])}
            tr=[(z["next_skip"],z["next_read"])for z in data["layers"][1]]
        else:
            laws,tr=make(ys[pos],q,H)
            if fixed:
                laws=tools['rebalance'](laws,p,ys[pos],fixed,H,A,{'k':k,'V':V})
                valid(laws,tr)
            n=len(laws)
            if width is not None:
                assert n<=width
                if strict:check_prescribed(laws,tr,p,q)
        if common is None:common=tr
        assert common==tr
        sig={j:output(a)for j,a in laws.items()}
        if allsig:
            assert sig.keys()==allsig[0].keys()
            variable.update(j for j in laws if sig[j]!=allsig[0][j])
        allsig.append(sig)
        if pos in selected:
            raw=model["save"](data) if model else encode(laws,tr)
            sec["verify"](raw,p,q,n)
            examples[pos]=raw
    assert len(variable)==price and set(examples)==set(selected)
    ratio=Q()
    for i,j in combinations(range(len(points)),2):
        denom=max(dist(a,b) for a,b in zip(points[i],points[j],strict=True))
        num=max((tv(allsig[i][k],allsig[j][k])for k in variable),default=Q())
        assert num<=bound*denom,(price,i,j,num,denom,bound)
        if denom:ratio=max(ratio,num/denom)
    summary=dict(price=price,width=n,method=method,theta=str(theta),splits=sorted(H),
                 eligible_star=list(G),maximum_ratio=str(ratio),bound=str(bound),
                 pairs=len(points)*(len(points)-1)//2,decoded=len(examples))
    print("PASS choice",json.dumps(summary,sort_keys=True),flush=True)
    return examples,summary

def audit(points,document,indices):
    """Compatibility entry point for the independent fixed suite."""
    examples,summary=construct(points,None,indices,document)
    return examples,Q(summary['maximum_ratio'])

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("points",type=Path,help="nonempty array of rational [p,q] pairs")
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument("--prescribed",type=int,metavar="N",help="require uniform190 responses and at most N labels")
    mode.add_argument("--check",type=Path,help="check a free price certificate")
    parser.add_argument("--emit",type=int,help="produce one machine by zero-based index")
    args=parser.parse_args()
    try:
        points=env["profiles"](json.loads(args.points.read_bytes()))
        document=json.loads(args.check.read_bytes(),object_pairs_hook=env["unique"]) if args.check else None
        if args.check and type(document)is not dict:raise ValueError("invalid certificate")
        indices=None if args.emit is None else [args.emit]
        with redirect_stdout(sys.stderr if indices else sys.stdout):
            examples,summary=construct(points,args.prescribed,indices,document)
    except (ValueError,TypeError,KeyError,OSError,IndexError,ZeroDivisionError) as err:
        parser.error(str(err))
    if args.emit is not None:sys.stdout.buffer.write(examples[args.emit])
if __name__=="__main__":main()
