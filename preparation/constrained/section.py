"""Verify or evaluate an affine choice of machines on two simplices.

Rows in the certificate have a key and eight coefficients. Keys (0,i,b,j)
modify middle transitions to j. For terminal responses (1,j,c,t), t indexes
a histogram. -1 denotes a skip in either kind of row. Four coefficients apply
to p, four to q. No products of varying parameters occur on a path.
"""
from pathlib import Path
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product,combinations_with_replacement
from math import factorial,prod
from contextlib import nullcontext,redirect_stdout
import copy,json,sys,runpy,argparse,re

if not __debug__:raise SystemExit('Use Python with assertions enabled')
here=Path(__file__).resolve().parent
tables=runpy.run_path(str(here/'tables.py'))
base=tables['base']
alphabet=tuple(range(5))
Y=list(combinations_with_replacement(alphabet,5))
V=list(combinations_with_replacement(alphabet,4))
grid=tuple(product(range(1,5),repeat=2))
bary=(Q(1,4),)*4
def unit(i):return tuple(Q(int(i==j)) for j in range(1,5))
def normalize(doc):return (json.dumps(doc,sort_keys=True,separators=(',',':'))+'\n').encode()
def vector(s):
    if not re.fullmatch(r'[0-9]+(?:/[1-9][0-9]*)?(?:,[0-9]+(?:/[1-9][0-9]*)?){3}',s):
        raise argparse.ArgumentTypeError('expected four comma-separated nonnegative fractions')
    v=tuple(map(Q,s.split(',')))
    if sum(v)!=1:raise argparse.ArgumentTypeError('weights must sum to 1')
    return v
def where(doc,k):
    t,i,c,j=k
    assert all(type(u) is int for u in k)
    assert t in (0,1) and 0<=i<len(doc['layers'][1+t]) and -1<=c<5
    assert 0<=j<(len(doc['layers'][2]) if t==0 else len(Y))
    row=doc['layers'][1+t][i]
    prefix='' if t else 'next_'
    return row[prefix+'skip'] if c==-1 else row[prefix+'read'][c]
def load(n):
    def read(name):
        return json.loads((here/(name+'.json')).read_bytes(),object_pairs_hook=base['rev']['unique'])
    name='affine'+str(n)
    doc=read(name)
    assert list(map(len,doc['layers']))==[126,179,n]
    original=base['law']['load']((here.parent/'exact/data/machine179.json').read_bytes())
    original_first,original_mid,_=original['layers']
    assert doc['layers'][0]==original_first
    for old,new in zip(original_mid,doc['layers'][1],strict=True):
        assert (old['skip'],old['read'])==(new['skip'],new['read'])
    axes={}
    for t,i,c,j,*coef in read(name+'-axes'):
        k=(t,i,c,j)
        where(doc,k)
        assert k not in axes and len(coef)==8
        values=tuple(map(Q,coef))
        assert any(values) and not sum(values[:4]) and not sum(values[4:])
        axes[k]=values
    paths={(i,c) for (t,i,c,j) in axes if not t}
    dest={j for (t,i,c,j) in axes if not t}
    last={i for (t,i,c,j) in axes if t}
    assert not last&dest
    print('PASS width',n,'varying middle branches',sorted(paths),'destinations',sorted(dest),
          'varying terminal labels',len(last),'entries',len(axes))
    return doc,axes,last
def lift(doc,axes,p,q):
    assert all(len(v)==4 and min(v)>=0 and sum(v)==1 for v in (p,q))
    out=copy.deepcopy(doc)
    for k,t in axes.items():
        row=where(out,k)
        key=str(k[-1])
        mass=Q(row.get(key,0))+sum(a*b for a,b in zip(p+q,t,strict=True))
        assert 0<=mass<=1
        if mass:row[key]=str(mass)
        else:row.pop(key,None)
    return out
def verify(raw,p,q,size):
    base=tables['base']
    fwd,rev=base['fwd'],base['rev']
    doc=fwd['decode'](raw.decode())
    assert fwd['validate'](doc)==((126,179,size),(Q(),Q(),Q(17,252)),Q(17,252),15750)
    rep=rev['verify'](doc)
    assert list(rep['reached'])==[126,179,size] and rep['worst_sum']=='17/252' and rep['stops']==19530
    fees=tables['table'](doc)
    total=0
    for (h,a,b),fee in fees.items():
        w=h+(a,)
        if len(set(w))==4 and w.count(0)>=2:
            i=next(i for i in range(1,5) if i not in w)
            price=Q(w.count(0),3)*(4*p[i-1]+(8+q[i-1] if b==0 else Q(7,2) if b==i else 4))
        else:price=tables['center'](w,b)
        assert 336*fee==price
        n=5*factorial(5)//prod(factorial(h.count(i)) for i in range(5))
        total+=fee*n
    assert len(fees)==3150 and total/5**8==Q(48,15625)
    print('PASS width',size,'peak 17/252 mean 48/15625',sha256(raw).hexdigest())
def common(variants,last):
    # On a fixed label and old part, lack of a common minimizer could
    # permit a strictly larger prepared mass inside the product.
    for j in sorted(last):
        rows=[d['layers'][2][j]['read'] for d in variants]
        for w in V:
            targets=[str(Y.index(tuple(sorted((*w,c))))) for c in alphabet]
            minimizers=set(alphabet)
            for row in rows:
                mass=[Q(row[c].get(k,0)) for c,k in enumerate(targets)]
                small=min(mass)
                minimizers.intersection_update(c for c,x in enumerate(mass) if x==small)
            assert minimizers,(j,w)
    print('PASS simultaneous minima on',len(last)*len(V),'changing label / old-part pairs')
def audit(n,args=None):
    doc,axes,last=load(n)
    if args:
        out=normalize(lift(doc,axes,*args))
        verify(out,*args,n)
        return out
    variants=[]
    signatures=set()
    for i,j in grid:
        p,q=unit(i),unit(j)
        d=lift(doc,axes,p,q)
        raw=normalize(d)
        variants.append(d)
        signatures.add(sha256(raw).digest())
        verify(raw,p,q,n)
    assert len(signatures)==16
    common(variants,last)
    assert lift(doc,axes,bary,bary)==doc
    for p,q in [(bary,bary),(vector('0,1/3,0,2/3'),vector('3/7,0,4/7,0')),
                (vector('1/2,1/3,1/9,1/18'),vector('1/13,6/13,5/13,1/13'))]:
        verify(normalize(lift(doc,axes,p,q)),p,q,n)
    print('PASS width',n,'16 extreme points and three rational examples')
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--width',type=int,default=197,choices=(197,201))
    parser.add_argument('--emit',nargs=2,type=vector,metavar=('P','Q'))
    a=parser.parse_args()
    with (redirect_stdout(sys.stderr) if a.emit else nullcontext()):out=audit(a.width,a.emit)
    if a.emit:sys.stdout.buffer.write(out)
