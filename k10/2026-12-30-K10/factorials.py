"""Hypothetical unrestricted previous occurrences, conditional on known label words.
Compute the exact integer #spellings. No floating point or third-party packages.
"""
from collections import Counter
import heapq,io,math,sys
from array import array
from pathlib import Path
if not __debug__ or len(sys.argv)>2:raise SystemExit('Use python3 -IBS factorials.py [ku]')
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D))
import k10 as K
from ref10 import dv


def factors(col):
    # The input here consists of ordinary U8 distances, not label deltas.
    word=array('I')
    totals=array('I')
    for i,d in enumerate(dv.ints(col)):
        assert d<=i
        if d:
            label=word[i-d]
            totals[label]+=1
        else:
            label=len(totals)
            totals.append(1)
        word.append(label)
    return Counter(totals)


def cardinality(counts):
    # The product of (size-1)! for every non-empty class.
    numbers=[math.factorial(m-1)**k for m,k in counts.items() if m>=3]
    heapq.heapify(numbers)
    while len(numbers)>1:
        z=heapq.heappop(numbers)*heapq.heappop(numbers)
        heapq.heappush(numbers,z)
    return numbers[0] if numbers else 1


def bits(z):
    assert z>=1
    return (z-1).bit_length()


def report(root):
    all_counts=Counter()
    total=cases=frames=largest=0
    for key in K.ORDER:
        counts=Counter()
        source=K.one(K.stored(root,'U',key),'U',key,True)
        reader=io.BytesIO(source)
        assert dv.header(reader,b'D15U8\n')[0]==key
        local=0
        for j in range(K.U.PIN[key]['frames']):
            _,pkt=dv.read_frame(reader)
            raw,_=dv.inflate(pkt[1:],True)
            col=dv.fields(raw)[4]
            groups=factors(col)
            size=sum(m*n for m,n in groups.items())
            largest=max(largest,size)
            b=bits(cardinality(groups))
            counts.update(groups)
            local+=b
            frames+=1
            print('FRAME',key,j+1,size,sum(groups.values()),max(groups,default=0),b,flush=True)
        assert reader.read(2)==b'0\n'
        cost=bits(cardinality(counts))
        assert cost<=local
        cases+=cost
        total+=local
        all_counts.update(counts)
        print('CASE',key,'frame bits',local,'pooled bits',cost,flush=True)
    assert sum(all_counts.values())==2700302 and sum(n*m for m,n in all_counts.items())==12201179
    assert frames==37 and largest<=710000
    num=cardinality(all_counts)
    joint=bits(num)
    print('MAX column',largest,'max multiplicity',max(all_counts),'classes with >=3',sum(n for m,n in all_counts.items() if m>=3))
    print('BITS per frame',total,'per case',cases,'combined',joint)
    print('CHECK SUMS',num%1000000007,num%1000000009)
    assert joint<=cases<=total and 1<<(joint-1)<num<=1<<joint


if __name__=='__main__':report(Path(sys.argv[1]) if len(sys.argv)>1 else D/'ku')
