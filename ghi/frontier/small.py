"""A three-letter counterexample to the necessity of a fully read prefix.

All masses in the tables are multiples of 1/20. Columns enumerate partial
transcripts of each positive length followed by feasible histograms in
lexicographic order (star comes after 2). The fully observed rows are
recovered from the law. Nothing from a solver is imported.
"""
from itertools import product
from math import comb,prod
from fractions import Fraction as Q

A=range(3)
STAR=-1
SIG=(*A,STAR)
OUT=tuple(g for g in product(range(4),repeat=3) if sum(g)==3)
TABLES={
    '000':'5660603303023303022020430300400011200200031304000300201010200310000030000000003000000000030220200',
    '001':'54242620303021021212022002103012002112012014000030111120002102001200012000020110101120004100000000002100000000000210000000000000021010100101',
    '012':'a02220222002220222060111021010121000110010101010011021011101110200010111001100010101210110201110010101100011001100011001010101001100101110011000101010101100011001100111011104',
    'special':'55243621404022011212033003003012003134014200000160151160000002001200012110012010101120004110101001002110010010000210300120001200010001100100'
}

def fits(x,g):
    return all(x.count(i)>=g[i] for i in A)

def target(x):
    d,r=divmod(20,comb(len(x),3))
    assert 4<=len(x)<=6 and not r
    return tuple(d*prod(comb(x.count(i),g[i]) for i in A) for g in OUT)

def partial(w):
    return product(*[(i,STAR) for i in w])

def verify(label,literal):
    special=label=='special'
    head=tuple(map(int,'001' if special else label))
    it=iter(int(c,16) for c in literal)
    out={}
    for d in (1,2,3):
        for h in product(SIG,repeat=d):
            if STAR in h:
                out[h]=tuple(next(it) if fits(head+h,g) else 0 for g in OUT)
        for t in product(A,repeat=d):
            rest=[out[h] for h in partial(t) if STAR in h]
            out[t]=tuple(p-sum(q) for p,q in zip(target(head+t),zip(*rest)))
            assert min(out[t])>=0,('negative residual',t)
    assert next(it,None) is None
    def mass(h):
        return sum(out[h]) if h else 20
    # A row is obtained by dividing both stopped outputs and continuation
    # masses by the incoming weight. Zero-weight rows can be arbitrary.
    for d in range(3):
        for h in product(SIG,repeat=d):
            for a in A:
                assert mass(h)==mass(h+(STAR,))+mass(h+(a,)),('flow',h,a)
        for w in product(A,repeat=d):
            for a in A:
                dist=tuple(map(sum,zip(*(out[h] for h in partial(w+(a,))))))
                assert sum(dist)==20 and dist==target(head+w+(a,))
            common=tuple(map(min,zip(*(target(head+w+(a,)) for a in A))))
            skipped=tuple(map(sum,zip(*(out[h+(STAR,)] for h in partial(w)))))
            assert all(p>=q for p,q in zip(common,skipped))
            assert sum(common)-sum(skipped)==11*int(special and w==(1,2))
    if special:
        # Even an arbitrary exact machine that is optimal through step 5
        # on this cylinder has P(read 4 and 5) <= 9/20 at the selected word.
        skip4=sum(out[(STAR,)])
        skip5=mass((1,STAR))+mass((STAR,STAR))
        overlap=sum(map(min,zip(*(target(head+(i,j)) for i,j in product(A,repeat=2)))))
        assert (skip4,skip5,overlap)==(5,8,2)
        assert mass((1,2))==8<20-skip4-skip5+overlap==9<11
        print('P(all five)',Q(8,20),'upper',Q(9,20),'excess',Q(11,20),'uniform mean',Q(11,20*3**5))
    return out

def main():
    assert __debug__
    for key,value in TABLES.items():
        tab=verify(key,value)
        print('prefix',key,'positive-length rows',len(tab),'digits',len(value))
    print('PASS exact answers at every stop, excess only on 00112 before step 6')
    try:
        verify('special','6'+TABLES['special'][1:])
    except AssertionError:
        print('REJECT changed partial mass')
    else:
        raise ArithmeticError('mutation accepted')

if __name__=='__main__':main()
