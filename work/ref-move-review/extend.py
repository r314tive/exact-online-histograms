"""Independent check of reversed cycle and extra q4 mass at positive endpoint.
Command from unrestricted: nice -n15 python3 -IBS ref-move-review/extend.py
"""
from pathlib import Path
from fractions import Fraction as Q
import hashlib, runpy, os, sys, json, math, platform
from itertools import product, combinations
from functools import lru_cache
wd=Path(__file__).resolve().parent
assert __debug__ and sys.flags.isolated and os.nice(0)>=15
rv=runpy.run_path(str(wd/'replay.py'))
c0=runpy.run_path(str(wd.parent/'ref-move/construct.py'))
V,Y,old,add,A,labs,e,shape,observed,combine,tv,decorated,unpack=map(rv.get,('V','Y','old','add','A','labs','e','shape','observed','combine','tv','decorated','unpack'))
def amended(n,p,q,r,t,g,z,x=Q(),y=Q()):
    q=tuple(map(Q,q))
    d=c0['build'](n,p,q,r,t,g,z,x,y)
    v,h,k,F,w=shape(n,r)
    terms={}
    def inc(i,c,j,d0):
        for off in (0,1):
            l=162+5*i+off
            scale=540 if off else 212 if i==1 else w if i==2 else 324
            a=(l,c,j)
            terms[a]=terms.get(a,Q())+(-1)**off*Q(d0,scale)
    a0=r*q[3]
    for i,dx in [(2,a0),(1,-a0/2),(3,-a0/2)]:
        for c in A:inc(i,c,add[c,(0,0,0,4)],dx)
    for i,j,dx in [(2,3,-a0),(1,4,a0/2),(3,4,-a0/2)]:
        h0=Y.index(tuple([0,0,0]+[l for l in (1,2,3,4)if l not in (i,j)]))
        inc(i,-1,h0,dx)
        inc(j,-1,h0,-dx)
    for j in (3,4):
        a0=(6 if j==3 else -6)*q[j-1]
        for i,kup,kdn in [(1,2,7-j),(2,7-j,1),(j,1,2)]:
            inc(i,0,add[0,(0,0,0,kup)],a0)
            inc(i,0,add[0,(0,0,0,kdn)],-a0)
    for (l,c,j),dt in terms.items():
        f=d['layers'][2][l]
        b=f['skip'] if c==-1 else f['read'][c]
        val=Q(b.get(str(j),0))+dt
        assert type(val)==Q and 0<=val<=1,(l,c,j,dt,val,n,p,q,r,t,g,z,x,y)
        if val:b[str(j)]=str(val)
        else:b.pop(str(j),None)
    r2=decorated(unpack(d['layers'][2][172]))
    res=tuple(w*(r2.get((0,add[0,(0,0,0,j)]),0)-r2.get((-2,(0,0,0,j)),0))for j in (1,3,4))
    assert res==(12*q[3],6*(q[0]+q[1])-z,12*q[2]+6*(q[0]+q[1])+z)
    return d
def high(n,r,d,lam,p,q,x=Q(),y=Q()):
    """Rational high-B gates with c=1/2. For given B compute lam from the target."""
    q=tuple(map(Q,q))
    s=1-q[0]
    def tilt(m):
        a,rho,_=next(c0['nodes'](m))
        t=c0['cheb'](m,a)[0]
        u=c0['cheb'](m,a-(1+a)*s)[0]
        return lam*(t-u)/((1-t)*s) if s else lam*rho
    X,Y0=tilt(d),tilt(d-1)
    t=(1+(q[3]-q[1])*X)/2
    g=r*q[0]*(1+(q[3]-q[1])*Y0)/2
    z=6*(q[3]*q[0]*Y0-q[1]*X)
    return amended(n,p,q,r,t,g,z,x,y)
def derivatives(n,r):
    v,h,k,F,w=shape(n,r)
    for d,lam in [(2,Q(9,10)),(3,Q(1)),(4,Q(7,8)+Q(1,20)),(10,Q(1)),(47,Q(1))]:
        R,S=(next(c0['nodes'](m))[1]for m in (d,d-1))
        B=((F+6)*lam*R+(r+6)*(1+lam*S))/w
        def scaled(k0):
            s=Q(k0,d)
            a,b=(high(n,r,d,lam,e[0],q)['layers'][2][172]for q in [(1-s,0,0,s),(1-s,s,0,0)])
            a,b=observed(unpack(a))[0],observed(unpack(b))[0]
            return {j:a.get(j,0)-b.get(j,0)for j in a.keys()|b.keys()}
        deriv=combine([{}]+[scaled(j)for j in range(1,d+1)],{j:Q(d*(-1)**(j-1)*math.comb(d,j),j)for j in range(1,d+1)})
        assert tv({},deriv)==B
        print('PASS exact amended derivative',n,r,d,lam,float(B))
def main():
    print(platform.platform(),platform.machine(),sys.version,'nice',os.nice(0))
    for f in [Path(__file__),wd/'replay.py',wd.parent/'ref-move/construct.py']:
        print(hashlib.sha256(f.read_bytes()).hexdigest(),f.name)
    sh=(wd/'replay.py').read_text().split('def scan(')[1]
    sh='def scan('+sh.split('        if r:\n            assert d0*w')[0]
    sh+=r"""
        assert pl+(c0*Q(5,24)+d0+15*g0+12*z0)/den[l]<Q(4,5)*F/w,(n,r,l,rates[l])
    print('observed q, t, g1, z',*[','.join(map(str,rates[l]))for l in labs[::2]])
    """
    sh=sh.replace('assert rates[172]==[12,F,int(bool(r)),1]','assert rates[172][0]<=12+r and rates[172][1:]==[F,int(bool(r)),1]')
    machine=json.loads((wd.parent.parent/'exact/data/machine179.json').read_bytes())
    rv['base'].__globals__['machine']=machine
    env=dict(rv,module={'build':amended})
    exec(compile(sh,'amended-check','exec'),env)
    for n in (189,188):
        doc,allsets,paths=rv['base'](n)
        for r in (12,0):
            env['scan'](n,r,doc,allsets,paths)
            derivatives(n,r)
    print('PASS')
if __name__=='__main__':main()
