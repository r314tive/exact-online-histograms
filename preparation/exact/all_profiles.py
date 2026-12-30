"""Check all choices of the rank parameter, using three exact implementations."""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from collections import Counter
from itertools import combinations
import runpy,sys,platform,json,gc
if not __debug__: raise SystemExit('Enable assertions')
here=Path(__file__).resolve().parent
for listing in ['SOURCES','GENERATOR']:
    for line in (here/(listing+'.sha256')).read_text().splitlines():
        d,s=line.split('  ')
        assert sha256((here/s).read_bytes()).hexdigest()==d,s
assert sha256((here/'all_five.py').read_bytes()).hexdigest()=='96b676fc8be012817b1cbed9ee39b800c3106174a2032fe21aeddf60a8a3b95c'
spec=runpy.run_path(str(here/'all_five.py'))
fwd=runpy.run_path(str(here/'reference/challenge.py'))
rev=runpy.run_path(str(here/'reference/backward.py'))
law=runpy.run_path(str(here/'model.py'))
rank=runpy.run_path(str(here/'ranks.py'))['rank']
ends={0:'5f4bbaffc8366735445acec42ec15734af3b12bf06b7428500c2508c301fbee6',31:'7afbdbbd9475e1b49be1e1f28c40a6361c3290dd8e52fed934f75d4577f3c60e'}

def verify_profile(mask,pairs,fees):
    # The full set of ordered-prefix differences. The machines read the
    # first five letters exactly, retaining their histogram.
    m={}
    total=0
    hit=Counter()
    for w,(d,n) in fees.items():
        h,a,b=w[:5],w[5],w[6]
        j=int(b)
        full=len(set(h))==5
        special=sorted(h+a)==sorted('01234'+b)
        target=Q(0)
        if special:
            target=Q(1 if not full and mask&(1<<j) else 2,63)
        if full and a!=b and ''.join(sorted(a+b)) in pairs:
            target=Q(1,63)
        assert d==target,('profile',mask,w,d,target)
        m.setdefault(''.join(sorted(h+a)),{}).setdefault(h+a,{})[j]=d
        total+=d*n
        hit[str(d)]+=n
    assert len(m)==210
    diff=[]
    for group in m.values():
        u=next(iter(group.values()))
        for v in group.values():
            diff.append(tuple(v[i]-u[i] for i in range(5)))
    r=rank(diff)
    assert r==mask.bit_count()-len(pairs)
    assert total/(5**8)==Q(32,65625)+(5-r)*Q(16,328125)
    n,m=mask.bit_count(),len(pairs)
    assert hit==Counter({'0':381625-1200*m,'1/63':1200*(n+m),'2/63':9000-1200*n}), (mask,pairs,hit)
    return r,total/(5**8)

def one(mask,pairs):
    data=spec['encode'](mask,pairs)
    sig=sha256(data).hexdigest()
    if not pairs and mask in ends:assert sig==ends[mask]
    widths=(126,181+mask.bit_count(),171+2*len(pairs))
    peaks=(Q(0),Q(0),Q(2,63))
    assert fwd['validate'](fwd['decode'](data.decode()))==(widths,peaks,Q(2,63),15750)
    rep=rev['verify'](json.loads(data,object_pairs_hook=rev['unique']))
    assert tuple(rep['reached'])==tuple(rep['widths'])==widths
    assert rep['worst_sum']=='2/63' and rep['terminal']==15750 and rep['stops']==19530
    sizes,p,gaps,visits,counts=law['run'](law['load'](data))
    assert sizes==widths and tuple(p)==peaks and counts==[5**i for i in range(6,9)]
    r,mu=verify_profile(mask,pairs,gaps)
    if not pairs and mask in (1,7,30):
        # Same width and read laws are insufficient for the claimed profile.
        other=((mask << 1) & 31)|(mask>>4)
        assert other!=mask and other.bit_count()==r
        try:verify_profile(other,(),gaps)
        except AssertionError as e:assert e.args[0][0]=='profile'
        else:raise AssertionError('unchanged popcount mutation missed')
        assert len(rev['negatives'](law['load'](data)))==2
        print('PASS wrong support and two transition controls',mask)
    print('PASS mask',mask,'pairs',','.join(pairs) or '-','r',r,'width',widths[1],'mu',mu,'sha256',sig,flush=True)
    return r


def options():
    for mask in range(32):
        yield mask,()
        g=[str(i) for i in range(5) if mask&(1<<i)]
        edges=[''.join(edge) for edge in combinations(g,2)]
        for e in edges:yield mask,(e,)
        for e,f in combinations(edges,2):
            if len(set(e+f))==4:yield mask,(e,f)

if __name__=='__main__':
    print(platform.system(),platform.machine(),platform.python_version())
    if sys.argv[1:]==['--quick']:cases=[(n,()) for n in (0,1,3,7,15,31)]+[(3,('01',)),(31,('01','23'))]
    elif not sys.argv[1:]:cases=list(options())
    else:raise SystemExit('python3 -IBS all_profiles.py [--quick]')
    count=Counter()
    for mask,pairs in cases:
        count[one(mask,pairs)]+=1
        gc.collect()
    for bad in [(0,('01',)),(31,('01','12')),(31,('00',)),(31,('10',)),(31,('45',)),(32,())]:
        try:spec['build'](*bad)
        except ValueError:pass
        else:raise AssertionError(bad)
    assert sorted(count)==list(range(6))
    if not sys.argv[1:]:
        assert len(set(cases))==len(cases)==142
        assert list(count[k] for k in range(6))==[1,15,55,55,15,1]
    print('PASS',len(cases),'machines, ranks 0 to 5, forward, backward and independent profiles.')
    print('Every profile fits the uniform optimum at its rank. Six invalid configurations rejected.')
