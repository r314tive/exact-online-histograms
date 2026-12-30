"""Exploratory integer search only. Every printed success uses the exact verifier."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).parent.resolve()))
from independent import S, Z, W, obstruction, Q
def P(x):
    return x*(x+S)*(x+2*S)
def find(k):
    for j in range((6957*k)//1000-1,(6957*k)//1000+3):
        for i in range((21491*k)//1000-3,(21491*k)//1000+5):
            # Two fixed arguments u = p*t near the active constraints, plus u = 6p/B.
            # Truncation here may discard candidates. Passing requires a full proof.
            R = S+Z(i,49*k)+19*Z(j,49*k)+29*Z(-1,49)
            J = W(2,11)+Z(2*i,11*k)+19*Z(2*j,11*k)+28*Z(-2,11)
            U = 2*S+19*Z(6*j,i)+29*Z(-6*k,i)
            L = 11*k*P(J)//(2*S**3)+1
            H = min(49*k*P(R)//S**3,i*P(U)//(6*S**3))
            if L>H:
                continue
            d=(L+H)//2
            nlo = -W(6*i,d)-3*W(6*j,d)-16*Z(-6*j,d)-29*Z(6*k,d)
            if nlo>0:
                yield i,j,k,d,L,H,nlo
if __name__ == '__main__':
    found = 0
    for k in range(1,501):
        for row in find(k):
            print(row)
            i,j,k,d,*_=row
            try:
                obstruction(Q(i,d),Q(j,d),Q(k,d))
            except AssertionError:
                print("trial failed")
                continue
            found+=1
            if found==3:
                raise SystemExit(0)
