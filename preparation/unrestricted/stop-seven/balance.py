"""Verify the four-label direction independently on four exact base tables."""
from fractions import Fraction as Q
from pathlib import Path
import runpy,os,sys
from itertools import product,combinations,combinations_with_replacement
if not __debug__:raise SystemExit('use python3 -IBS')
u=Path(__file__).resolve().parents[1]
selectors=runpy.run_path(str(Path(__file__).with_name('products.py')))
p=selectors
c=p['c']
b=p['budget']
six=c['env']
cap=c['cap']
field=c['field']
A=tuple(range(5))
Y=list(combinations_with_replacement(A,5))
def number(y,t):return Y.index(tuple(sorted((*y,t))))
def check(tag,doc,axes,M,B,m):
    r0=Q(3,4)/M
    assert 0<r0<=B and 0<M<45
    def parse(x):return field['parse'](str(x),m)
    t={177:Q(1),178:-M/45,182:Q(-1),183:M/45}
    assert six['check_motion'](doc,axes,t,r0)
    assert c['early'](doc)
    old,mid,last=doc['layers']
    terms={(l,k,y):tuple(map(parse,v)) for a,l,k,y,*v in axes}
    assert len(terms)==len(axes)
    for k,j in product((-1,*A),range(179)):
        row=mid[j]['next_skip']if k==-1 else mid[j]['next_read'][k]
        x=sum(parse(row.get(str(l),'0'))*v for l,v in t.items())
        required={26:Q(1,41),27:Q(-1,46),20:Q(-1,41),21:Q(1,46)} if k==0 else {}
        assert x==required.get(j,0)*2*M/3,(tag,k,j,x)
    for row in old:
        for i in A:
            coef={'26':Q(1,41),'27':Q(-1,46),'20':Q(-1,41),'21':Q(1,46)}
            assert not sum(parse(d.get(k,'0'))*a for d in (row['next_skip'],row['next_read'][i])for k,a in coef.items())
    zero=(Q(),)*8
    for l,v in t.items():
        def displacement(k,y,left,right):
            x=terms.get((l,k,y),zero)
            assert not any(x[:4])
            return x[right+4]-x[left+4]
        def gains(c,left,right):
            return [sum(displacement(k,y,left,right)for k in (-1,c)) for y in range(126)]
        def tv(g):return sum(max(h,Q())for h in g)
        assert any(tv(gains(x,0,1))>0 for x in A)
        bound=max(tv(gains(x,a,b))for x in A for a,b in combinations(range(4),2))
        assert bound==(r0 if l in (177,182)else Q(1,60))
        assert bound+abs(v)*(B-r0)<=B
        for y in ((0,0,0,1),(0,0,0,2)):
            for k in A:
                i=number(y,k)
                raw=parse(last[l]['read'][k].get(str(i),'0'))
                floor=raw+min(terms.get((l,k,i),zero)[4:])
                assert floor>=Q(1,18)
        if l==177:
            g=gains(2,0,2)
            assert tv(g)==r0 and g[number((0,0,0,1),2)]>=0 and g[number((0,0,0,2),2)]<=0
    print('PASS direction',tag,'M',M,'slope',r0,'B',B,'1074 rows 630 histories 40 reserves')
def main():
    D=b['Dm']
    check('outside188',*b['build'](D),Q(99,2)-5*D/2,b['Bm'],22)
    check('outside189',*p['build'](Q(61,6)),Q(289,12),Q(9,289),0)
    check('inside',*c['pen']['interpolate']('short',Q(119,6)),Q(27),Q(9,212),0)
    check('unrestricted',*six['combine'](six['Dc']),six['M'],six['Bc'],901)
if __name__=='__main__':main()
