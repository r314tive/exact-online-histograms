"""Check the construction identities from raw tables, including the switch of sigma.

No reconstruction from a chosen support. For each label, take the componentwise
minima of its actual five read laws before comparing with the stated old parts.
For terminal 170 and the pair the equations use no q gradients.
"""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
import os,json,gzip,runpy
if not __debug__:raise SystemExit('use python3 -IBS')
U=Path(__file__).resolve().parents[1]
c=runpy.run_path(str(Path(__file__).with_name('exact_curve.py')))
A=c['arc']
I=(1,2,3,4)
def bracket(i,j):return (0,0)+tuple(v for v in I if v!=i and v!=j)
K=dict(zip(I,(44,33,26,20)))
W=A['index'][0,0,2,3,4]
def compare(name,z,cols,laws):
    d,D,_,_=c['scales'](name,z)
    eta=(2*d/D-2)/3
    dr=(4*D-d)/3
    r,t,j,k=(1,4,3,2)if name=='wide'else (1,2,3,4)
    fallback=d-Q(1,5)if name=='free'else ((2*D+d)/3 if name=='wide'else d)
    M=d+Q(15,2)if name=='long' else (135+d-4*D)/6
    sigma=z if name=='long' else 24/M
    x=12-dr
    y=(2-sigma)*D-x
    if name=='long':
        assert 24/M-z==3*z*(1856-1365*z)/(2031*z-432)>=0
    def weight(i,u,b):return cols[i].get((u,b),0)*(Q(123,2)if u in K.values()else 69)
    for h in I:
        label=165+5*h
        expected=dr if h==r else fallback if h==t else d
        assert weight(label,K[h],0)==expected
        for a in I:
            if a!=h:assert weight(label,K[h]+1,a)==expected
    assert weight(186,K[r]+1,0)==M
    assert weight(187,K[r],0)==d-dr-(Q(13,20)if name=='wide'else 0)
    for i in [170,186,187]:
        assert all(not any(v[5:])for v in laws[i].values())
        for p in I:
            scale=dr if i==170 else D
            raw={k:scale*(v[0]+v[p])for k,v in laws[i].items()}
            s=dr-3 if i==170 else x if i==187 else y
            assert {j:a for (b,j),a in raw.items()if b==-1 and a}=={W:s}
            def prep(a):return min(raw.get((b,A['combo'](bracket(r,a),b)),0)for b in range(5))
            obs=tuple(prep(a)for a in (t,j,k))
            if i==170:
                target={r:(1-4*eta,2*eta,2*eta),t:(0,Q(1,2),Q(1,2)),
                        j:(1-3*eta,0,3*eta),k:(1-3*eta,3*eta,0)}[p]
            else:
                u=(D-s)/2
                off=((p==k)-(p==j))*(1 if i==187 else -1)
                target=(0,u+off,u-off)
            assert target==obs,(name,z,i,p,obs,target)
            if i>=186:assert sum(target)+s==D
    return (24/M-z if name=='long' else Q())
def normalized(obj):
    doc,axes=obj
    return (doc,sorted(axes))
def enc(obj):return (json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n').encode()
def exported():
    for path,name,x in [
        ('read-root8/endpoint-b','d34425_3217',c['db']),
        ('read-root8/third-b','third',c['zb']),
        ('critic-f/simple','free',Q(203,20)),
        ('beyond-t/wide-endpoint','wide',c['zt']),
        ('next-root8/d11','arc',c['options'](Q(11))[1])]:
        payload=gzip.decompress((U/(path+'.json.gz')).read_bytes())
        doc,axes=c['interpolate'](name,x)
        raw=json.loads(payload)
        assert normalized(raw)==normalized([doc,axes]),(path,len(axes),len(raw[1]))
        print('PASS reconstructed exact table and axes',path,sha256(payload).hexdigest(),flush=True)
def main():
    n=0
    for name,(folder,xx)in c['nodes'].items():
        diff=[]
        for z,(_,cols,laws)in zip(xx,c['source'](name),strict=True):
            diff.append(compare(name,z,cols,laws))
            n+=1
        if name=='long':
            assert diff[0]==Q(3402167,37549700)and min(diff[:-1])>0 and not diff[-1]
            print('PASS old constant 24/M fails at seven nodes, first error',diff[0])
        else:assert not any(diff)
        print('PASS weights, skips and minima',name,len(diff),flush=True)
    print('PASS all construction formula tests',n,flush=True)
    exported()
if __name__=='__main__':main()
