"""Find recoding of cap with two privileged input-zero residual indices."""
from pathlib import Path
from fractions import Fraction as Q
import hashlib, sys, os, runpy, gzip, json, time
from itertools import product
assert __debug__ and os.nice(0)>=15
wd0=Path(__file__).resolve().parent
u0=wd0.parent
orig0=u0/'ref-displaced/spectrum'
tag=sys.argv[1]
arg=sys.argv[2]
assert tag.isalnum()
infile=orig0/'blend.py'
src=infile.read_text()
a=src.index('def swap('); b=src.index('def initial(')
src=src[:a]+'''def swap(p,q):
    obj=emit(p,q,cut=1)
    a,b,c=obj['layers']
    old=emit(perm(p),perm(q),cut=1)['layers'][2]
    for l in range(166,186):
        z=fliplabel(l)
        before=residual(c[l])
        after=Counter({(pi[k],flip(v)):Q(mass(z),mass(l))*x for (k,v),x in residual(old[z]).items()})
        assert sum(before.values())==sum(after.values()),(l,before,after)
        for (k,v),x in before.items():readcoeff(c[l],k,v,-x*xx)
        for (k,v),x in after.items():readcoeff(c[l],k,v,x*xx)
    return obj
''' +src[b:]
src+= """
doc,raw=json.loads(gzip.decompress((U/'confined188/cap.json.gz').read_bytes()))
axes={(l,c,y):tuple(map(Q,vec)) for layer,l,c,y,*vec in raw if layer==1}
def mass(l):
    if l<166:return Q(1)
    i,k=divmod(l-166,5)
    return [24,Q(53,3)if i==0 else Q(27),45,45,Q(35,3)if not i else Q(21,2)][k]
"""
# emit carries a different global dict. Avoid editing anything except this process' dict.
src+="""
emit.__globals__['axes']=axes
emit.__globals__['doc']=doc
"""
cfg={'__file__':str(infile),'__name__':'blendcap'}
exec(compile(src,str(infile),'exec'),cfg)
print('target',arg,'cap stationary recoding',flush=True)
eqsource=(orig0/'tflex.py').read_text()
eqsource=eqsource[:eqsource.index('env=runpy')]+"env=config0\n"+eqsource[eqsource.index('face=runpy'):]
eqsource=eqsource[:eqsource.index('for i,r in enumerate(aff):')]
flex=(orig0/'flex.py').read_text()
eqsource+=flex[flex.index('def feasible('):flex.index('    Path(__file__)')]
allcfg={'__file__':str(orig0/'tflex.py'),'__name__':'capflex','config0':cfg}
exec(compile(eqsource,'flexcap','exec'),allcfg)
if allcfg['x']:
 outfile=wd0/('solution-'+tag+'.json.gz')
 data=gzip.compress(json.dumps(allcfg['out'],sort_keys=True,separators=(',',':')).encode(),mtime=0)
 if not outfile.exists():outfile.write_bytes(data)
 assert data==outfile.read_bytes()
 print(len(data),hashlib.sha256(data).hexdigest())
print('cpu',time.process_time())
