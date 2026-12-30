from math import comb, factorial, gcd
from fractions import Fraction as F
from functools import reduce

def multiply(P,Q):
 R=[F(0)]*(len(P)+len(Q)-1)
 for i,p in enumerate(P):
  for j,q in enumerate(Q): R[i+j]+=p*q
 return R

def linear_factors(indices):
 return reduce(multiply,[[F(i),F(1)] for i in indices],[F(1)])

def term(P,c): return [v*c for v in P]
def add(P,Q): return [ (P[i] if i<len(P) else 0)+(Q[i] if i<len(Q) else 0) for i in range(max(len(P),len(Q))) ]

def numerator(K,t):
 # h(D+1,t)=F(D+1,t) - C_{D} + (D+1)C_{D-1}-C_{D-2} D(D+1)/2+ [t=3] C_{D-3} D(D+1)/5
 idx=set(range(min(t+1,K-2-t+1-(t==3)),K+1))
 fac=F(K,K-t)
 P=add(term(linear_factors(idx),fac),term(linear_factors(idx-set(range(t+1,K+1))),-fac*factorial(K-1)//factorial(t-1) if False else -fac*F(factorial(K-1),factorial(t-1))))
 for j,coeff in [(0,[-1]),(1,[1,1]),(2,[0,F(-1,2),F(-1,2)])]+([(3,[0,F(1,5),F(1,5)])] if t==3 else []):
  rest=idx-set(range(K-j-t+1,K-j+1))
  Q=term(multiply(linear_factors(rest),coeff),F(factorial(K),factorial(K-t)))
  P=add(P,Q)
 den=reduce(lambda a,b:a*b//gcd(a,b),[v.denominator for v in P],1)
 intP=[int(v*den) for v in P];g=reduce(gcd,intP)
 return [v//g for v in intP],F(g,den),idx
def rootsmod(P,p):return [i for i in range(p) if sum(v*i**j for j,v in enumerate(P))%p==0]
def div(P,r):
 if not P:return
 Q=[P[-1]]
 for p in P[-2:0:-1]: Q.append(p+r*Q[-1])
 return list(reversed(Q)),P[0]+r*Q[-1]

for K in [10]:
 for t in (3,5):
  P,c,idx=numerator(K,t)
  print("K,t",K,t,"P",P,"factor",c,"idx",sorted(idx))
  for r in range(-200,201):
   while len(P)>1 and not div(P,r)[1]:
    print("root",r); P=div(P,r)[0]
  print("reduced",P)
  for p in range(2,500):
   if not rootsmod(P,p):
    print("no root mod",p);break
