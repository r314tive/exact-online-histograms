"""Exact ranks of joint answer and decision probabilities at the two critical horizons."""
from itertools import product
from math import comb, gcd, lcm, prod
import time

def compositions(t,d):
    if d==1:yield (t,)
    else:
        for i in range(t+1):
            for rest in compositions(t-i,d-1):yield (i,)+rest

def differences(xs):
    # The free coordinates are x[1:]. The count x[0] is fixed by t.
    lookup={x[1:]:i for i,x in enumerate(xs)}
    for x in xs:
        a=x[1:]
        if sum(a)<=5:continue
        row=[]
        for y in product(*(range(d+1) for d in a)):
            c=prod(comb(i,j) for i,j in zip(a,y))
            row.append((lookup[y], c if (sum(a)-sum(y))%2==0 else -c))
        yield row

def matrix(T,L):
    suffixes=[p for j in range(L) for p in compositions(j,5)]
    for t in range(6,T+1):
        xs=list(compositions(t,5))
        den=[comb(t+sum(p)+1,5) for p in suffixes]
        unit=lcm(*den)
        active=[[prod(sorted(map(int.__add__,x,p))[:4]) for x in xs] for p in suffixes]
        for stencil in differences(xs):
            yield t,[sum(s*z[i] for i,s in stencil)*(unit//d) for d,z in zip(den,active)]

def primitive(row):
    g=gcd(*row)
    if g>1:return [z//g for z in row]
    return row

def exact_rank(rows,verbose=False):
    # Multiply a row by a nonzero integer, subtract a pivot row multiple,
    # then remove content. These operations preserve rational rank.
    pivots={}
    width=None
    n=0
    for t,x in rows:
        n+=1
        if width is None:width=len(x)
        assert len(x)==width
        i=0
        while i<width:
            pos=next((k for k,z in enumerate(x) if z),None)
            if pos is None:break
            i+=pos
            x=x[pos:]
            y=pivots.get(i)
            if y is None:
                pivots[i]=primitive(x)
                break
            u,v=y[0],x[0]
            g=gcd(u,v)
            u,v=u//g,v//g
            assert len(y)==len(x) and u*x[0]==v*y[0] and u
            x=primitive([u*a-v*b for a,b in zip(x[1:],y[1:])])
            i+=1
        if verbose and n%100==0:
            print(t,n,len(pivots),max(z.bit_length() for p in pivots.values() for z in p),round(time.process_time(),2),flush=True)
    return n,width,len(pivots)

def check():
    # The rows and columns are natural index sets, not inputs from the Lean run.
    expected={(6,8):462, (6,7):458, (7,8):788, (7,7):784, (7,6):726,
              (8,7):1075, (8,6):877, (8,5):756, (9,6):1008, (9,5):882}
    joint={}
    print('T L rows columns quotient ordinary joint',flush=True)
    for (T,L),value in expected.items():
        assert T<=L+4
        r,c,h=exact_rank(matrix(T,L))
        base=126*(T-3)
        assert r==comb(T+5,5)-base and c==comb(L+4,5)
        joint[T,L]=base+h
        assert base+h==value
        print(T,L,r,c,h,base,base+h,flush=True)
    for D,target in ((14,1065),(15,1210)):
        i=D-8
        parts=[joint[i,8]]+[joint[t,D-t]-joint[t-1,D-t] for t in range(i+1,10)]
        assert sum(parts)==target
        print('D',D,'increments',parts,'dimension',sum(parts),flush=True)
    print('PASS joint ranks')

if __name__=='__main__':check()
