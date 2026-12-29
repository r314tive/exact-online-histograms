"""Verification of the constants and strict endpoints in the lower bound below 156."""
from fractions import Fraction as Q
import platform

assert __debug__
eps=Q(1,10000)
eta=56*eps
tau=Q(2,5)
assert eta==Q(7,1250)
print(platform.system(),platform.machine(),platform.python_version())
def record(label,x):
    print(f"{label} = {x} ~ {float(x):.12f}")
for name,x in [('epsilon',eps),('eta',eta),('tau',tau)]:
    record(name,x)
assert eps<Q(1,56)
bad_first=5*eta/tau
first=Q(1,6)-eps-bad_first
need=Q(2,21)+eps
assert bad_first==Q(7,100) and first>need
record("first high-mass cap",bad_first)
record("remaining low first-skip mass lower bound",first)
record("two-answer cap",need)
record("first-skip margin",first-need)
c=Q(3,21)-eps
p=Q(2,21)-eps
cap=Q(3,56)/c+3*Q(1,56)/p
receiver=56*c*Q(6,100)
assert cap<Q(94,100) and receiver>tau
record("Q non-u upper bound",cap)
record("Zii lower bound via 0.06",receiver)
assert p>eta/tau
record("r-positive singleton weight margin",p-eta/tau)
assert tau+100*eta<2
record("uncovered diagonal cap",tau+100*eta)
def eligible(k):
    return tau+(2*(5-k)+5*eta)/50
def ineligible(k):
    return 50*k*eta
for k in (1,2):
    record(f"eligible cap, row size {k}", eligible(k))
    record(f"general ineligible cap, row size {k}", ineligible(k))
A=eligible(1)+ineligible(1)
assert A==Q(10507,12500)<1
record("A",A)
assert 1-A==Q(1993,12500)
record("crossing lower bound",1-A)
assert 13*(1-A)>2+eta
record("ratio", (2+eta)/(1-A))
record("ratio numerator margin",13*(1-A)-(2+eta))
final=eligible(2)+26*eta
assert final==Q(8327,12500)<Q(2,3)
record("refined ineligible cap",26*eta)
record("last pair cap",final)
assert Q(2,3)-final==Q(19,37500)
record("last pair margin",Q(2,3)-final)
print("All comparisons hold at epsilon = 1/10000.")
