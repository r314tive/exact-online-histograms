"""Compute exact ranks of six difference matrices. Only Python stdlib and cc."""
from array import array
from fractions import Fraction
from math import isqrt,lcm
from pathlib import Path
from subprocess import check_output,run
import tempfile

def primes():
    n=2147483647
    while n>2147480000:
        if all(n%d for d in range(3,isqrt(n)+1,2)): yield n
        n-=2

def lift(a,m):
    r,s,t=m,0,1
    while 2*a*a>=m:
        q,r=divmod(r,a)
        r,a=a,r
        s,t=t,s-q*t
    return Fraction(a,t)

def check(program,T,L):
    data=array('i',check_output([program,str(T),str(L),'0']))
    ns={}
    modulus=1
    for step,p in enumerate(primes(),1):
        output=check_output([program,str(T),str(L),str(p)],text=True).splitlines()
        m,n,rank=map(int,output[0].split())
        assert len(data)==m*n and len(output)==1+n-rank
        if step==1:
            # The C program transposes a wide matrix before reduction.
            if T<=7: matrix=list(zip(*(data[i:i+m] for i in range(0,len(data),m))))
            else: matrix=[data[i:i+n] for i in range(0,len(data),n)]
            sparse=[[(j,a) for j,a in enumerate(row) if a] for row in matrix]
        scale=pow(modulus,-1,p)
        for line in output[1:]:
            k,*v=map(int,line.split())
            old=ns.setdefault(k,[0]*n)
            ns[k]=[x+modulus*((y-x)*scale%p) for x,y in zip(old,v)]
        assert len(ns)==n-rank
        modulus*=p
        if step>20: raise ValueError('reconstruction needs more primes')
        for k,vec in ns.items():
            w=[lift(x,modulus) for x in vec]
            assert all(w[j]==int(j==k) for j in ns)
            den=lcm(*(x.denominator for x in w))
            x=[u.numerator*(den//u.denominator) for u in w]
            if any(sum(a*x[j] for j,a in row) for row in sparse): break
        else:
            r=126*(T-3)+rank
            print(f'T={T} L={L} D={len(data)//(m if T<=7 else n)}x{m if T<=7 else n} rank={rank} exact {"left" if T<=7 else "right"} kernel={n-rank} primes={step} r={r}')
            return r

if __name__=='__main__':
    here=Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory() as folder:
        program=Path(folder)/'early'
        run(['cc','-std=c11','-O2','-Wall','-Wextra','-Werror','-ftrapv','-o',program,here/'early.c'],check=True)
        a,b,c,d,e,f=[check(program,T,L) for T,L in ((6,8),(7,8),(7,7),(8,7),(8,6),(9,6))]
    assert (a,b,c,d,e,f)==(462,788,784,1075,877,1008)
    print(f'Early sum = {b}+{d-c}+{f-e} = {b+d-c+f-e}')
