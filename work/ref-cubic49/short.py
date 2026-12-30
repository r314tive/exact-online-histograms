"""Finite witness check with 17 cubic root brackets. No root finder or interval partition."""
from fractions import Fraction as Q
if not __debug__:
    raise RuntimeError("Enable assertions")


def jet(t,cs,ms,ks,constant=0):
    # k/S <= Z(c*t) <= (k+1)/S. Enclose F, F', F'' at t.
    lo,hi = [Q(constant),Q(0),Q(0)],[Q(constant),Q(0),Q(0)]
    for c,m,k in zip(cs,ms,ks,strict=True):
        a,b = 1+Q(k,S),1+Q(k+1,S)
        assert a>0 and 3*a*a>1 and a**3-a<=c*t<=b**3-b
        def term(y):
            d = 3*y*y-1
            return m*(y-1), m*c/d, -6*m*c*c*y/d**3
        for i,(l,r) in enumerate(zip(term(a),term(b))):
            lo[i] += min(l,r)
            hi[i] += max(l,r)
    return lo,hi


def proof(B,E,p,a,c,face,end,first,second):
    T = 6/B
    assert 0<p<E<B<Q(1,60) and 6*E<Q(1,25) and 6*p/B<Q(3,10)
    assert 2*(B+19*E+29*p)<Q(1,3)
    assert Q(3,5)*(B+19*E)+58*p<Q(1,6) and 16*E*Q(3,5)<Q(1,11)
    assert 0<a<c<T
    N,_ = jet(6,[-B,B,E,-E,p],[1,-1,-3,-13,-29],face)
    R,_ = jet(T,[1,E,-p],[-1,19,29],end,2)
    L,U = jet(a,[1,B,E,-p],[-1,1,19,29],first,1)
    A,D = jet(c,[1,B,E,-p,p],[-1,1,19,27,1],second)
    margins = [N[0],R[0],L[1],L[2],L[0]-a*U[1],A[1],-D[2],-D[0]-(T-c)*D[1]]
    print('outward lower numerators, denominator 10^10', [x*10**10//1 for x in margins])
    assert min(margins)>0


S = 10**7
proof(Q(16449207,10**9),Q(5325045,10**9),Q(765405,10**9),Q(26638,1000),Q(23869,100),
      [-535764,461094,156078,-163752,22883],
      [61916497,5116089,-1906513],
      [20980943,1721068,645414,-103548],
      [52568724,7877817,3848513,-1083080,811915])
print("PASS original direction")
proof(Q(3503,212950),Q(1134,212950),Q(163,212950),Q(26638,1000),Q(23868,100),
      [-535788,461112,156082,-163757,22884],
      [61915542,5116047,-1906520],
      [20980943,1721125,645431,-103552],
      [52567865,7877810,3848476,-1083081,811916])
print("PASS smaller integer direction")
