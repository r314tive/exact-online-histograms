"""Checked strengthening of sibling's 0ddce38f construction. Run from U.
Only changes the last read at input zero for T entries."""
from pathlib import Path
import runpy, os, sys, hashlib
try:
 root=Path(__file__).resolve().parents[1]
 path=root/'ref-139/source/verify.py'
 assert hashlib.sha256(path.read_bytes()).hexdigest()=='89f2010556bd2cce0513dc9a4f8b902e6a435eca27aafa8daa2111de7509478b'
 assert hashlib.sha256((path.parent/'construct.py').read_bytes()).hexdigest()=='d52db45fb90a2da2be27025d46c71d7f6d67578bcb5f5d880d318478b879c941'
except AssertionError:
 raise RuntimeError('Expected the original sibling sources at the recorded hashes.')
assert __debug__ and sys.flags.isolated and os.nice(0)>=15
env=runpy.run_path(str(path))
globals().update({k:v for k,v in env.items()if not k.startswith('__')})
orig_build=build
def amended(n,p,q,r0,t,g,z,x=Q(),y=Q()):
 doc=orig_build(n,p,q,r0,t,g,z,x,y)
 _,_,_,F,w=params(n,r0)
 for j in (3,4):
    for i,jplus,jminus in ((2,7-j,1),(1,2,7-j),(j,1,2)):
        for off in (0,1):
            m=540 if off else w if i==2 else M[i]
            b=doc['layers'][2][E[i]+off]['read'][0]
            for k,sign in ((jplus,1),(jminus,-1)):
                h=key('000'+str(k),0)
                v=Q(b.get(h,0))+Q(6*sign*(-1)**off*q[j-1],m)
                assert v>=0,(n,i,j,off,k,v)
                if v:b[h]=str(v)
                else:b.pop(h,None)
 return doc
def validate():
 print(platform.platform(),platform.machine(),sys.version,'nice',os.nice(0))
 for name in (Path(__file__),path,path.parent/'construct.py',path.parent/'zero188.json.gz',path.parent/'zero189.json.gz'):
    print(hashlib.sha256(name.read_bytes()).hexdigest(),name.name)
 code=path.read_text().split("if __name__")[0]
 code=code[code.index('def check(n,r0)'):]
 def sub(a,b):
    nonlocal code
    assert code.count(a)==1,(a,code.count(a))
    code=code.replace(a,b)
 sub('ds[l]/Q(4)', '5*ds[l]/Q(24)')
 sub('if i==0 and not x and not y:', 'if True:')
 sub('[6,F,r0,12]','[12,F,r0,12]')
 sub('==6+F+r0+12','==12+F+r0+12')
 sub("print('PASS limiting vectors aligned',6,F,r0,12)","print('PASS limiting vectors aligned',12,F,r0,12)")
 sub('Q(27,2)*dz[l]','12*dz[l]')

 sub('print(\'PASS angles', '''for i in range(4):
        for j in range(4):
            q=P[j]
            for t in (0,1):
                for z in sorted({Q(),6*(q[0]+q[1]),-6*(q[0]+q[1])}):
                    for g in sorted({Q(),r0*q[0]}):
                        t4=Q(6)*(q[0]+q[1])+12*q[2]+z
                        tt=[Q(),12-t4,t4]
                        # Input 0 gives the desired residual on E_2.
                        f=build(n,P[i],q,r0,t,g,z)['layers'][2]
                        row=lift(law(f[172]))
                        assert [w*(row[0,'0000'+str(a)]-row[-2,'000'+str(a)])for a in (1,3,4)]==tt
    print('PASS angles''')
 cfg=globals().copy()
 cfg['build']=amended
 exec(compile(code,'exact-cycle-adaptation','exec'),cfg)
 for n,r0 in product((189,188),(12,0)):cfg['check'](n,r0)
if __name__=='__main__':validate()
