"""Independent CLI, exact-field, near-breakpoint and mutation checks."""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from math import isqrt
import os,json,runpy,subprocess,sys
if not __debug__:raise SystemExit('use python3 -IBS')
here=Path(__file__).resolve().parent
sel=runpy.run_path(str(here/'choose.py'))
field=sel['continuation']
rad=sel['rad']
encode=sel['sec']['normalize']
F=field['Surd']
p=(Q(1,9),Q(2,9),Q(2,3),Q())
q=(Q(1,7),Q(2,7),Q(3,7),Q(1,7))
def fail(where,fn):
    try:fn()
    except (ValueError,TypeError,ZeroDivisionError,AttributeError,AssertionError)as err:
        print('REJECT',where,type(err).__name__,flush=True)
        return 1
    raise AssertionError('unexpected acceptance '+where)
def between(a,b,k=72):
    # locate the exact root inside two rational grid points
    d=10**k
    lo,hi=int(a)*d,(int(a)+2)*d
    assert Q(lo,d)<b<Q(hi,d)
    while hi-lo>1:
        c=(lo+hi)//2
        if Q(c,d)<b:lo=c
        else:hi=c
    assert Q(lo,d)<b<Q(hi,d)
    return Q(lo,d),Q(hi,d)
def command(b,ok=True):
    word=lambda v:','.join(map(str,v))
    r=subprocess.run([sys.executable,'-IBS',str(here/'choose.py'),'--emit','188',
                      str(b),word(p),word(q),'--exact'],capture_output=True)
    if not ok:
        assert r.returncode==2 and b'outside the certified interval' in r.stderr and not r.stdout,r.stderr
        print('REJECT outside certificate',b,flush=True)
        return 1
    assert r.returncode==0 and b'PASS select' in r.stderr and b'PASS width 188' in r.stderr,r.stderr
    m,=[int(l.split()[1])for l in r.stderr.splitlines()if l.startswith(b'radicand ')]
    raw=r.stdout
    assert encode(json.loads(raw))==raw and (not m or isqrt(m)**2!=m)
    assert rad['verify'](raw,p,q,188,m)
    B=sel['special'][b] if b in sel['special'] else b
    seg,costs,use=sel['select'](188,B,False,True)
    assert encode(use(p,q))==raw and costs[1]==B and costs[2]==costs[0]
    print('PASS export',b,seg,'radicand',m,sha256(raw).hexdigest(),flush=True)
    return raw,m
def arithmetic():
    neg=0
    for m in [2,3,7,65521,11544121,916369,10**112+1,10**112-1]:
        t=field['sqrt'](m)
        k=isqrt(m)
        assert k<t<k+1 and t**2==m and 1/t==t/m and abs(t-(k+1))==k+1-t
        assert (t-k)*(t+k)==m-k*k and t**-1*t==1 and t**0==1
        assert field['parse'](str((t-1)/2),m)==(t-1)/2
        assert (3*t+5)/(t-1)*(t-1)==3*t+5
        for a,b in [(k,-1),(k+1,-1),(-k,1),(-k-1,1),(0,1),(1,0),(0,0)]:
            v=F(a,b,m)
            assert bool(v)==(bool(a)or bool(b))
            assert (v>0)==rad['positive']((a,b),m)
        assert (F(k,2,m)*F(k,-2,m),Q(2)*t-t)==(k*k-4*m,t)
    assert field['sqrt'](4)==2 and F(3,2,9)==9 and F(1,0,0)==1
    t=field['sqrt'](3)
    for k,f in [
        ('mixed product',lambda:t*field['sqrt'](2)),
        ('mixed order',lambda:t<field['sqrt'](2)),
        ('nonexact',lambda:t+0.125),
        ('noninteger',lambda:t**Q(1,2)),
        ('denominator',lambda:t/0),
        ('immutable',lambda:setattr(t,'m',7)),
        ('rational input with root',lambda:field['parse']('1~2',0)),
        ('imaginary',lambda:field['sqrt'](-1)),
        ('noncanonical square',lambda:field['parse']('1~1',9)),
        ('noncanonical zero',lambda:field['parse']('1~0',7)),
        ('duplicate',lambda:field['unique']([('a',1),('a',2)])),
        ('low parameter',lambda:field['options'](Q(9))),
        ('high parameter',lambda:field['options'](Q(13)))]:
        neg+=fail(k,f)
    print('PASS integer pairs versus normalized field and strict parser',flush=True)
    return neg
def controls(raw,m):
    neg=0
    for b in (-1,0,1,16,m+1):
        neg+=fail('radicand '+str(b),lambda:rad['verify'](raw,p,q,188,b))
    neg+=fail('wrong p',lambda:rad['verify'](raw,p[::-1],q,188,m))
    neg+=fail('wrong q',lambda:rad['verify'](raw,p,q[::-1],188,m))
    def corrupt(law):
        doc=json.loads(raw)
        for row in doc['layers'][1 if law=='next_read' else 2]:
            for terms in row[law]:
                if len(terms)<2 or not any('~'in s for s in terms.values()):continue
                a,b=list(terms)[:2]
                u,v=(field['parse'](terms[j],m)for j in (a,b))
                eps=F(0,Q(1,10**150),m)
                assert 0<eps<min(u,v)
                terms[a],terms[b]=str(u-eps),str(v+eps)
                assert u+v==field['parse'](terms[a],m)+field['parse'](terms[b],m)
                return encode(doc)
        raise RuntimeError('test did not find a row')
    for law in ('next_read','read'):
        broken=corrupt(law)
        neg+=fail('shift '+law,lambda:rad['verify'](broken,p,q,188,m))
    return neg
def main():
    neg=arithmetic()
    total=0
    for label,base,k in [('Bstar',9,65521),('Bb',10,11544121),('Bt',12,916369)]:
        B=sel['special'][label]
        d=Q(75,2)-3/(4*B)
        a,b=between(base,d)
        raw,m=command(label)
        total+=1
        assert k==m
        raw,m=command(field['cap'](a))
        total+=1
        if label=='Bt':
            neg+=command(field['cap'](b),False)
        else:
            raw,m=command(field['cap'](b))
            total+=1
            if label=='Bstar':neg+=controls(raw,m)
    for d in [field['da'],Q(41,4),Q(4063,380),Q(11),Q(1071,94),Q(9541,820),Q(12)]:
        raw,m=command(field['cap'](d))
        total+=1
        assert bool(m)==(d in [11,12])
    assert total==15 and neg==23,(total,neg)
    print('PASS full CLI machines',total,'negative controls',neg)
if __name__=='__main__':main()
