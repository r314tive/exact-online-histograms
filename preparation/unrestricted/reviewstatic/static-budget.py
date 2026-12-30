"""Symmetric enumeration of necessary rank and support patterns.
No algebraic independence assumption on different profiles or powers.
The table is a cover before the final analytic contradictions.
"""
from itertools import combinations, permutations,product
from collections import Counter,defaultdict
if not __debug__: raise RuntimeError("Enable assertions")
I=(0,1,2,3)
E=tuple(combinations(I,2))
def edge(i,j):return tuple(sorted((i,j)))
def powers(total,n):
    if n==0:
        if total==0:yield ()
        return
    for v in range(total+1):
        for x in powers(total-v,n-1):yield (v,*x)
# For z=0 attach all single-star suppliers. Each nonaxis target
# requires its own centre. Two line endpoints cannot lie in one triangle.
survivors=[]
for mask in range(64):
    left={e for k,e in enumerate(E) if mask&(1<<k)}
    axes=set(E)-left
    for rem in range(len(left)+1):
        for L in powers(rem,4):
            if any(not L[i] and any(i in e for e in left)for i in I):continue
            if any(set(combinations(t,2))<=left and sum(L[i]<=1 for i in t)>=2 for t in combinations(I,3)):continue
            assert len(axes) in (2,6)
            if len(axes)==2:
                assert L==(1,1,1,1) and len(set().union(*map(set,axes)))==4
            survivors.append((axes,L))
assert len(survivors)==4
print('PASS   z=0 coverage',len(survivors),'graphs including all choices of ranks')
# A varying branch and two of its varying coordinates can always be
# relabelled 0,01,02. A rank-one axis can be the unit or a non-unit line.
J=0
moving={(0,1),(0,2)}
signs=Counter()
patterns=defaultdict(set)
detail=defaultdict(set)
def shape(active,ax):
    c=len(active)
    if c==0:return 'empty'
    if c==1:
        if len(ax)==2:return 'matching' if len(set.intersection(*map(set,ax)))==0 else 'wedge'
        return str(len(ax))
    if c==2:
        j,k=sorted(active);d,e=sorted(set(I)-active)
        de=(d,e);jk=(j,k)
        if de not in ax:
            assert len(ax)==1
            q,=ax
            return 'active' if q==jk else 'cross'
        rest=ax-{de}
        if not rest:return 'de'
        if jk in rest:return 'de,jk' if len(rest)==1 else 'de,jk,jd'
        if len(rest)==1:return 'de,jd'
        a,b=map(set,rest)
        if not a&b:return 'de,jd,ke'
        return 'de,jd,je' if a&b<=active else 'de,jd,kd'
    if c==3:
        if not ax:return 'none'
        if len(ax)==1:return 'jk' if set(next(iter(ax)))<=active else 'jd'
        p,q=map(set,ax)
        if not p&q:return 'jd,ik'
        return 'jd,jk' if p&q<=active else 'jd,kd'
    return str(len(ax))
for z in range(1,5):
    for D in range(2,7-z):
        for vec in powers(D,10):
            L=vec[:4]
            if any(D-l<2 for l in L):continue
            ax={e:cost for e,cost in zip(E,vec[4:]) if cost}
            active={i for i in I if L[i]}
            missing=set(I)-active
            c=len(active)
            if z>=3 and active&{1,2}:continue
            # One-dimensional edge subspaces are classified exactly by
            # whether they contain the unit. Higher dimensions may vary.
            for bit in product((False,True),repeat=len(ax)):
                has_unit={e for e,v in zip(ax,bit)if v}
                unit={e for e in has_unit if ax[e]==1}
                mobile_axis=set(ax)-unit
                if z>=3 and any(set(e)&active for e in mobile_axis):continue
                if z<=2 and any(edge(i,j)not in has_unit for i,j in combinations(missing,2)):continue
                # A nonaxis movement at a line comes from that line alone
                # in h_0. The same holds for a unit axis modulo the axis.
                line_forced=set()
                for e in moving-mobile_axis:
                    if not L[J]:break
                    if L[J]==1:
                        if z<=2 and e not in ax and e[1] not in active:break
                        line_forced.add(e)
                else:
                    ok=True
                    full=defaultdict(set)
                    for i in I:
                        candidates=set()
                        nonzero=set()
                        for j in set(I)-{i}:
                            piv=edge(i,j)
                            allow=bool(L[j]) and not (j==J and piv in line_forced)
                            if allow or piv in has_unit:candidates.add(j)
                            else:full[i].add(j)
                            if allow or any(j in e for e in ax):nonzero.add(j)
                        if not candidates or len(nonzero)<2:
                            ok=False
                            break
                        if len(candidates)==1:
                            j,=candidates
                            # Unique positive g at ij forces G_ij to use j if the
                            # pivot lacks u. If absent d has no axis jd, G_ij[jd]
                            # then vanishes but U[jd] needs the j component.
                            if z<=2 and edge(i,j) not in has_unit and L[j]==1:
                                if any(edge(j,d)not in ax for d in missing-{i,j}):
                                    ok=False
                                    break
                            op=tuple(sorted(set(I)-{i,j}))
                            if not (set(op)&active) and op not in has_unit:
                                ok=False
                                break
                    if not ok:continue
                    if z==1 and (len(full)>2 or any(w in full for r in full for w in full[r])):continue
                    if z==1:
                        # Two nonaxis neighbours of an absent centre d require
                        # the unique external on their B rows. The comparison
                        # L_k[id]=0, L_k[ik]=u rules out a line i unless ik is axial.
                        if any(not ({edge(i,k),edge(i,d),edge(k,d)}&set(ax))
                               and L[i]==1 for d in missing for i,k in permutations(set(I)-{d},2)):
                            continue
                        # With only lines, a changed nonaxis 0i removes centre
                        # 0 from U and every L. All nonaxis neighbours of 0 need
                        # the same broad supplier. Two must be linked by an axis.
                        if max(L)<=1 and line_forced-set(ax):
                            nb={j for j in I if j!=J and edge(J,j) not in ax}
                            if len(nb)>2 or not nb<=active or any(edge(i,j) not in ax for i,j in combinations(nb,2)):
                                continue
                    assert D+z==6 and all(q==1 for q in ax.values())
                    assert J in active
                    form=shape(active,set(ax))
                    if z==3:
                        assert all(q<=1 for q in L)
                        assert (c,form) in {(1,'matching'),(2,'de')}
                    if z==2:
                        if c==3 and form=='jd':
                            # Active line J changes towards the two other
                            # active vertices. The only axis misses J.
                            assert active=={0,1,2} and all(J not in e for e in ax)
                        elif c==3 and form=='none':
                            assert L[J]==2
                        else:
                            assert c==4 and not ax
                    if z==1:
                        if c==2:
                            other,=active-{J}
                            if form=='de':assert L[J]==L[other]==2
                            if form=='de,jk':assert L[J]==2 and L[other]==1
                            if form in {'de,jd,je','de,jk,jd'}:
                                assert len(moving-set(ax))==0
                                assert sum(J in e for e in ax)==2
                        if c==3:
                            d,=missing
                            assert edge(J,d) in ax and form=='jd,ik'
                        if c==4:assert not ax and sorted(L)==[1,1,1,2]
                    signs[z]+=1
                    patterns[z,c].add(shape(active,set(ax)))
                    detail[z,c].add((L,tuple(sorted(ax)),tuple(sorted(has_unit))))
assert patterns=={
 (1,2):{'de','de,jd,je','de,jk','de,jk,jd'},
 (1,3):{'jd,ik'},(1,4):{'0'},
 (2,3):{'jd','none'},(2,4):{'0'},
 (3,1):{'matching'},(3,2):{'de'}}
assert signs=={1:20,2:6,3:4}
for (z,c) in sorted(patterns):
    print('z',z,'c',c,'shapes',sorted(patterns[z,c]),'rank/support projections',len(detail[z,c]))
print('Raw surviving necessary patterns',sorted(signs.items()))
