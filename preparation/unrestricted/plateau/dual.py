"""One polynomial certificate for the 3 observations and the static U bound.
Read-only. Uses the earlier common/rows.py for the exposed-face basis.
No tables, no searches, no solver. Run with python3 -IBS dual.py.
"""
from pathlib import Path
from fractions import Fraction as Q
import os, platform, runpy, sys
from itertools import permutations
from collections import Counter
assert __debug__
print(platform.platform(),sys.version,(os.nice(0) if hasattr(os,'nice') else 'n/a'))
here=Path(__file__).resolve().parent
ctx=runpy.run_path(str(here.parent/'common'/'rows.py'))
globals().update({k:v for k,v in ctx.items() if not k.startswith('__')})
al,be,ga,om=Q(123,112),Q(69,56),Q(45,112),Q(15,112)
def scaled(weights,fn,z,u):return lin((weights,fn(z,u)))
def check(i0,b):
    # For the remainder use e_a. Labels i0,b here are a,b in the text.
    # The equality we test uses the amount of U outside the movers, with
    # the available U on h_a and four R rows as upper bounds for the movers.
    # Subtracting these upper bounds is safe by the equal-weight lemma.
    L=[(-10,unit)]
    positive=[]
    vanish=[]
    budget=[]
    for i in I:
        x=b if i==i0 else i0
        z=(K[i]+2,x)
        w=(W[i],x)
        n0=(K[i],0)
        q=Qb(i); r=R(i,x); v=U[i]; y=sub(x,i)
        L.extend(((al,P(n0,v)),(-be,P(r,v))))
        if i==i0:
            L.append((-be,P(h(i),v)))
            L.extend((-be,P(q,V(i,j))) for j in notin(i))
            positive.append((be,S(q,skip(i))))
        else:
            L.extend(((2*be,P(q,v)),(2*be,S(q,skip(i)))))
            positive.append((2*be,S(q,skip(i))))
        budget.extend([(al,S(n0,skip(i))),(al,P(n0,v)),*((al,P(n0,V(i,j))) for j in notin(i))])
        wt=(W[i],0)
        assert wt in pure
        positive.append((be,P((K[i]+1,0),v)))
        positive.extend((om,(S if j==-1 else P)(wt,t)) for j,t in sp[wt] if (j,t)!=(-2,v))
        if i in (i0,b):
            positive.append((be,S(r,y)))
            for t in notin(i,x):
                positive.append((om,P(w,a(x,t))))
                vanish.append((-ga,P(z,a(x,t))))
            # Non-strictness at the two reciprocal centres kills Y(z).
            # Z mass 45/2, but U mass at most 18. Hence n_i is nonzero
            # and the non-axis line must have generator (1,1,1).
            assert sp[z]=={(-1,y),(-2,v)}|{(-2,a(x,t)) for t in notin(i,x)}
            eq((ga,S(z,y)),(ga,P(z,v)),*((ga,P(z,a(x,t))) for t in notin(i,x)),(-Q(45,2),unit))
            eq((ga,P(z,v)),(al,P((K[i],x),v)),(-18,unit))
            for t in notin(i,x):
                eq((1,proj(z,a(x,t))),(-1,proj(z,n(x,i))),(-3,P(z,a(x,t))))
        else:
            l,=notin(i,i0,b)
            positive.extend(((Q(4,3)*be,S(r,y)),(om,P(w,a(x,b))),(al,P((K[i],x),a(x,b)))))
            vanish.extend(((-ga/3,proj(z,a(x,l))),(om/3,proj(w,a(x,l)))))
            # W need not be separately identified in the 854 rows. Its
            # projection is determined by the C and F-hat constituents.
            ff=[(K[i]+d,x)for d in (3,4,5)]
            for j in [z,w,*ff]:
                assert sp[j]=={(-1,y),(-2,v),(-2,a(x,b)),(-2,a(x,l))}
                assert j in pure and foot(j)<=edges(x)
                assert proj(j,n(x,b))=={}
                eq((1,proj(j,a(x,l))),(1,S(j,y)),(-3,P(j,a(x,l))))
            eq((1,proj(w,a(x,l))),(-4,proj(z,a(x,l))),*((1,proj(j,a(x,l))) for j in ff))
        eq((al,S(n0,skip(i))),(ga,S((K[i]+2,0),skip(i))),(-9,unit))
    eq(*budget,(-50,unit))
    assert all(c>0 and all(val>=0 for val in vec.values()) for c,vec in positive)
    eq(*L,*[(-c,v)for c,v in positive+vanish])
    return len(positive),len(vanish)
for i0,b in permutations(I,2):
    sizes=check(i0,b)
print('PASS all 12 ordered centres, budget 50, single U-certificate',sizes,
      'nonnegative terms (zeros allowed) and projections/forced zeros')
# Combine all 18 observations, tracking every coefficient as a token.
# The token B_{j,k} is v_j(e_k)+g_j(e_k), used only through the drop
# sum_j (B_{j,k}-B_{j,j}) = 5+G+D.
for i0 in I:
    S=Counter()
    J=notin(i0)
    for j,k in permutations(J,2):
        l,=J-{j,k}
        # First event, second event, third event with multiplier 3.
        S['one']+=2
        for t in (l,k):
            S['v',t,k]+=1
            S['v',t,i0]-=1
        S['g',j,k]+=1
        S['g',j,j]-=1
        for v in ('v','g'):
            S[v,j,k]+=3
            S[v,j,j]-=3
    for k in J:
        for j in J:
            for v in ('v','g'):
                S[v,j,k]-=4
                S[v,j,j]+=4
        S['one']+=20
        S['G']+=4
        S['D']+=4
    for j in J:
        S['v',j,i0]+=4
        S['v',j,j]-=4
    S['one']-=4
    S['eps']+=4
    assert S==Counter(one=68,G=12,D=12,eps=4)
print('PASS 4 x 18 ordered event coefficients, 6R Lp >= 68 + 12(G+D) + 4eps + 4V')
assert 3*68==4*51
assert tuple(3*x-4*y for x,y in [(12,2),(12,0),(4,1),(4,0)])==(28,36,8,12)
print('PASS 18R(Lp-2/9) >= 28G+36D+8eps+12V+4(51+2G+eps-R)')
print('Inputs: exposed-face basis, reciprocal non-strict centres, 14-label classification, transfer and column drops.')
