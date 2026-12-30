"""Count source strings promised to attain minimum byte length in base 128.
Read K10U columns directly. At step i count occurrences in the preceding
127 positions, preceding 16383 positions, and whole prefix. No XZ encoder.
"""
import io,heapq,sys
from array import array
from collections import Counter
from pathlib import Path
if not __debug__ or len(sys.argv)>2:raise SystemExit('Use python3 -IBS minimum.py [ku]')
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D))
import k10 as K
from ref10 import dv


def count(data,delta,base=128):
    if base<2:raise ValueError("base below 2")
    bound=base**3
    word=array('I')
    short,mid,all_seen,last=(array('I') for _ in range(4))
    narrow=Counter()
    free=Counter()
    for i,x in enumerate(dv.ints(data)):
        if i>=bound:raise ValueError("three-digit model exceeded")
        if i>=base:short[word[i-base]]-=1
        if i>=base**2:mid[word[i-base**2]]-=1
        if not x:
            label=len(last)
            for table in (short,mid,all_seen,last):table.append(0)
        else:
            if delta:
                move=(x+1)//2 if x%2 else 1-x//2
                label=word[-1]+move
                assert 0<=label<len(last)
            else:
                assert 1<=x<=i
                label=word[i-x]
                assert last[label]==i-x
            n=all_seen[label]
            nearest=i-last[label]
            assert 0<nearest<base**3
            k=short[label] or mid[label] or n
            assert k==(short[label] if nearest<base else mid[label] if nearest<base**2 else n)
            assert 1<=k<=n
            narrow[k]+=1
            free[n]+=1
        for table in (short,mid,all_seen):table[label]+=1
        last[label]=i
        word.append(label)
    return narrow,free


def product(counter):
    items=[x**n for x,n in counter.items() if x>1]
    heapq.heapify(items)
    while len(items)>1:
        value=heapq.heappop(items)*heapq.heappop(items)
        heapq.heappush(items,value)
    return items[0] if items else 1


def bits(c):
    return (product(c)-1).bit_length()


def report(root):
    all_frames=all_cases=0
    by_flag=[Counter(),Counter()]
    sum_flag=[0,0]
    unlimited=Counter()
    for key in K.ORDER:
        content=K.stored(root,'U',key)
        src=io.BytesIO(content)
        assert dv.header(src,b'D15K10U\n')[0]==key
        case=Counter()
        one=0
        for j in range(K.U.PIN[key]['frames']):
            _,pkt=dv.read_frame(src)
            assert pkt[0]<4
            delta=pkt[0]//2
            raw,_=dv.inflate(pkt[1:],True)
            tight,free=count(dv.fields(raw)[4],delta)
            unlimited.update(free)
            length=bits(tight)
            by_flag[delta].update(tight)
            sum_flag[delta]+=length
            case.update(tight)
            one+=length
            print('FRAME',key,j+1,delta,sum(tight.values()),sum(tight.values())-tight[1],length,flush=True)
        assert src.read(2)==b'0\n'
        pooled=bits(case)
        all_cases+=pooled
        all_frames+=one
        print('CASE',key,'frame bits',one,'pooled bits',pooled)
    all_min=by_flag[0]+by_flag[1]
    z=product(all_min)
    print('TIES',sum(all_min.values())-all_min[1],'of',sum(all_min.values()))
    for i,group in enumerate(by_flag):
        print('SUBSET',i,'frame bits',sum_flag[i],'pooled bits',bits(group))
    print('BITS per frame',all_frames,'per case',all_cases,'combined',(z-1).bit_length(),flush=True)
    print('CHECK SUMS',z%1000000007,z%1000000009,flush=True)
    # Duplicate the unconditional count by multiplying the numbers of choices at each step.
    all_z=product(unlimited)
    print('UNRESTRICTED',(all_z-1).bit_length(),all_z%1000000007,all_z%1000000009)
    assert (all_z-1).bit_length()==30907898 and (all_z%1000000007,all_z%1000000009)==(515867792,597461175)
    assert (z-1).bit_length()<=all_cases<=all_frames and z<=all_z


if __name__=='__main__':report(Path(sys.argv[1]) if len(sys.argv)>1 else D/'ku')
