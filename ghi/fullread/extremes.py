"""Exact mixed contrasts of the last skip. Pure Python. No files written.

A row is the multiplicity vector of the unordered letter pairs
01 02 03 04 12 13 14 23 24 34. Signs of the contrasts do not matter.
Replacing each off-star difference e_i-e_j by (e_0-e_j)-(e_0-e_i)
gives an integer recurrence. A 40-bit key stores ten small multiplicities.
This is a numerical exhaustion, separate from the formal proof for one row.
"""
from itertools import combinations, product
from math import comb, prod
from collections import Counter
from fractions import Fraction


def stars(row):
    # Number of occurrences of letter i rather than zero, for i=1,...,4.
    n=sum(row)
    result=0
    for v in product(*(range(1,t+1) for t in row)):
        z=n-sum(v)
        if z>0:
            den=max(z,*v)
            g=prod(v)*z//den
            result+=(-1)**z*g*prod(comb(a,b) for a,b in zip(row,v))
    return result


def extreme(n,show=False):
    if not 5<=n<=15:
        raise ValueError(n)
    pairs=list(combinations(range(5),2))
    changes=[(1<<(4*k),1<<(4*(i-1)),1<<(4*(j-1)))
             for k,(i,j) in enumerate(pairs) if i]
    freq=Counter()
    table={}
    witness=()
    largest=-1
    def visit(k,left,code,nonzero):
        nonlocal largest,witness
        if k<9:
            for a in range(left,-1,-1):
                visit(k+1,left-a,code+(a<<(4*k)),k if k>=4 and a else nonzero)
            return
        code+=left<<36
        if left:
            nonzero=9
        if nonzero:
            sub,x,y=changes[nonzero-4]
            val=table[code-sub+y]-table[code-sub+x]
        else:
            val=stars(tuple((code>>(4*i))&15 for i in range(4)))
        table[code]=val
        freq[abs(val)]+=1
        if abs(val)>largest:
            largest=abs(val)
            witness=tuple((code>>(4*i))&15 for i in range(10))
    visit(0,n,0,0)
    if sum(freq.values())!=comb(n+9,9) or len(table)!=comb(n+9,9):
        raise ArithmeticError('roster')
    print(n,len(table),len(freq),largest,freq[largest],witness,Fraction(largest,2**(n-1)*comb(n+1,5)),flush=True)
    if show:
        print('abs value by multiplicity',sorted(freq.items())[-12:])
    return largest,witness


if __name__=='__main__':
    print('n labelled-multigraphs values maximum ties first-row implied-full-read-bound')
    for num in range(5,15):
        extreme(num,num==14)
    print('first test',stars((10,2,1,1)))
