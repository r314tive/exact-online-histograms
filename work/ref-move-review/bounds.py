"""Numerical illustrations of the proved scalar estimates. No fit or optimization oracle."""
from math import sin, cos, tan, pi, isclose
from fractions import Fraction as Q
import hashlib, os, sys, platform
from pathlib import Path
assert os.nice(0)>=15 and __debug__
print(platform.platform(),platform.machine(),sys.version,'nice',os.nice(0))
print(hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),Path(__file__).name)
H=Q(139,6)
C=H+1
assert H/C==Q(139,145)
assert Q(23,24)<H/C
# Thresholds for the edge-direction argument D=3 and D>=4.
assert (H-Q(1,6))*Q(1119,100)*Q(13,16)>H*9
assert (H-Q(1,8))*Q(5,4)*Q(5,6)>H
assert (H-Q(1,4))*Q(24,5)>H*4
assert 2*Q(1414,1000)+2>Q(24,5)
assert Q(1414,1000)**2<2 and Q(173,100)**2<3
assert 6+3*Q(173,100)==Q(1119,100)
print('PASS rational threshold arithmetic')
def K(d):return d/tan(pi/(4*d))
def nodes(d):
    c=cos(pi/(2*d))
    for j in range(1,d+1):
        y=cos(j*pi/d)
        t=(c-y)/(1+c)
        wt=K(d)*(1-y)/(d*d*(c-y)*(2 if j==d else 1))
        yield j,t,wt/t
def calc(d):
    k=K(d);oldK=K(d-1)
    h=float(H);c=float(C)
    ss=list(nodes(d))
    assert isclose(sum(w for j,t,w in ss),k,rel_tol=1e-8)
    assert isclose(sum(w*t for j,t,w in ss),k/d,rel_tol=1e-8)
    assert isclose(sum((-1)**(j-1)*w*t for j,t,w in ss),1,rel_tol=1e-8)
    delta=(k/d-1)/2
    assert 0<delta/k<1/6
    basic=(h-delta/k)/(c-delta/k)
    if d>2:
        tau=delta/(k-k/d)
        assert h*d*d/(1-tau)<h*k-delta
    cases=[]
    for parity in [0,1]:
        subset=[(j,t,w)for j,t,w in ss if j%2==parity]
        for j0,u in [(0,0),*( (j,t)for j,t,w in subset ),(-1,1)]:
            W=sum(w*max(t-u,0)for j,t,w in subset)
            bound=((h-u)-W/k)/(c-u)
            cases.append((bound,parity,j0))
    val,par,j0=max(cases)
    # For q_a,q_b on the free edge and z near 0 use a stronger threshold
    # delta requested by the piecewise estimate, instead of the basic bound.
    # Derive a uniform coefficient for the edge using two independent estimates:
    # diameter <= b-1 and chord length 1-z gives D^2*(b-1)/(1-z),
    # and z>=3/16 gives event bound H - 3*(1-1/D)/16 before division by b.
    edge2=(h-(1-1/d)*3/16)/(c-(1-1/d)*3/16)
    # The preceding near-edge uses d^2 * min(b-1,H)/b <= d^2 H/C.
    edge2=max(float(H/C)*d*d/k*16/13,edge2)
    if d==2:edge2=max(float(H/C)*d*d/k,(h-(1-1/d))/(c-(1-1/d)))
    overall=max(23/24,val,edge2)
    overall=min(basic,overall)
    low=max(((254+6)*k+(r+6)*oldK)/(278+r)/k for r in [0,12])
    boost=max(((254+6)*k+(r+6)*(1+oldK))/(278+r)/k for r in [0,12])
    assert low<boost<overall<=basic<float(H/C)
    return [d,low,boost,basic,overall,par,j0,(float(H/C)-overall)*k/d]
print('D ref_move amended basic_upper piecewise_upper parity knot gap_over_D')
for d in range(2,129):
    row=calc(d)
    if d in (2,3,4,5,7,10,20,30,40,47,50,100,128):print(*row)
for d in (200,400,800,1200):print(*calc(d))
print('PASS numeric checks for degrees 2..128 and 200,400,800,1200')
