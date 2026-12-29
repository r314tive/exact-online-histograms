"""Integer precision rule for Theorem 1.2. No large-horizon LP is attempted."""
from fractions import Fraction as R
from math import comb, factorial
import sys

def rule(m,k,eps):
    assert m>=2 and k>=2 and eps>0
    c=k+1+(2*m-1).bit_length()
    A=m*m*k*k
    U=1+k*k+k+2*k*A
    B=k*m*(2*(k-1)+comb(k-1,2))
    Q=(k+B+R(k*k*(2*k+1),c)+16*c+2*k*A+8*k*c+
       k*(k-1)+2*k+2*k*(R(4*m,c)+R(9,2*c*c)))
    n=max(2,1+int(4*(Q+U)/eps))
    width=2*(Q+U)/n
    assert width<eps/2
    return n,n**4-1,width

def report(m,k,eps):
    print('m',m,'K',k,'tolerance',eps)
    if m==1 or m>k:
        print('coefficient = 0')
        return
    n,power,width=rule(m,k,eps)
    print('sufficient n',n,'sufficient M = 2^'+str(power))
    print('proved width before rounding <=',width)
    print('upper bound from Algorithm R',R(factorial(k),k**(k-1)) if m==k else k)
    print('LP at this M was not run.')

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    if len(sys.argv)>1:
        m,k,eps=sys.argv[1:]
        report(int(m),int(k),R(eps))
    else:
        for k in (2,3,4,5):report(k,k,R(1,100))
        for m in range(2,12):
            for k in range(2,12):
                for eps in (R(1),R(1,10),R(1,100),R(1,1000)):
                    n,power,width=rule(m,k,eps)
                    assert 0<width<eps/2 and power==n**4-1
        print("PASS 400 integer choices of n, no large LP evaluated")
