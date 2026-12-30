"""Fixed-width tags for the rows that improve on a universal bit mask.

The sender computes a conditional ordinal of the high digits. Their sum
at the receiver is obtained by integer division. The anchor field provides
all residues. The tag is self-contained given the box and cut, and its bit
length is independent of every digit and of the actual total.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import rates
from shared import need


class Table:
    def __init__(self,box,h):
        self.box=tuple(box)
        self.h=h
        self.Q=1<<h
        self.anchor,self.low,self.high,w=rates.split(box,h)
        self.pieces=[(a,d) for _,a,d in self.high]
        hist,self.before,self.word=rates.packed(self.pieces,True)
        self.high_cost=(max(hist)-1).bit_length()
        self.cost=sum(self.low)-h+self.high_cost

    def ways(self,j,s):
        buf=self.before[j]
        i=self.word*s
        if not 0<=i<len(buf):return 0
        return int.from_bytes(buf[i:i+self.word],'little')

    def rank(self,high):
        # Order the vectors with a fixed total by the last digit first.
        target=sum(a*x for (_,a,_),x in zip(self.high,high,strict=True))
        number=0
        for j in reversed(range(len(high))):
            a,d=self.pieces[j]
            x=high[j]
            need(0<=x<1<<d,'digit')
            for m in range(x):number+=self.ways(j,target-a*m)
            target-=a*x
            need(self.ways(j,target)>0,'missing prefix')
        need(target==0 and 0<=number<1<<self.high_cost,'rank')
        return number

    def unrank(self,target,number):
        digits=[]
        for j in reversed(range(len(self.high))):
            a,d=self.pieces[j]
            for x in range(1<<d):
                count=self.ways(j,target-a*x)
                if number<count:break
                number-=count
            else:raise ValueError('ordinal outside high fibre')
            digits.append(x)
            target-=a*x
        need(target==number==0,'unconsumed rank')
        return digits[::-1]

    def encode(self,x):
        need(len(x)==len(self.box) and all(0<=v<1<<d for v,(_,d) in zip(x,self.box)),'box')
        tag=self.rank([x[i]>>self.low[i] for i,a,d in self.high])
        for i,b in enumerate(self.low):
            if i!=self.anchor:tag=(tag<<b)|(x[i]&((1<<b)-1))
        need(0<=tag<1<<self.cost,'tag length')
        return tag

    def decode(self,tag,total):
        need(0<=tag<1<<self.cost and total>=0,'tag or sum')
        x=[0]*len(self.box)
        for i in reversed(range(len(self.low))):
            b=self.low[i]
            if i!=self.anchor:
                x[i]=tag&((1<<b)-1)
                tag>>=b
                total-=x[i]*self.box[i][0]
        need(total>=0,'offset')
        high,x[self.anchor]=divmod(total,self.Q)
        for (i,a,d),v in zip(self.high,self.unrank(high,tag),strict=True):
            x[i]+=v<<self.low[i]
        need(all(0<=v<1<<d for v,(_,d) in zip(x,self.box)),'output')
        return x


def trial(box,values,h,best):
    tab=Table(box,h)
    total=sum(a*x for (a,d),x in zip(box,values,strict=True))
    tag=tab.encode(values)
    need(tab.cost==sum(d for a,d in box)-best,'not optimal')
    need(tab.decode(tag,total)==values,'fixed tag mismatch')


def examples():
    from itertools import product
    count=0
    for box,h in [([(1,4),(1,4)],2), ([(1,3),(3,3),(2,2)],2),
                  ([(1,3),(6,2),(4,1)],2), ([(1,2),(2,1)],2),
                  ([(1,2)]*6,1), ([(1,1)]*9,1)]:
        tab=Table(box,h)
        seen=set()
        for x in product(*(range(1<<d) for a,d in box)):
            s=sum(a*v for (a,d),v in zip(box,x))
            tag=tab.encode(x)
            need((s,tag) not in seen and tab.decode(tag,s)==list(x),'exhaustive')
            seen.add((s,tag));count+=1
    print('PASS 6 boxes,',count,'explicit tags with their sums')
    # Nine equal one-bit fields. At h=1 the particular split is loose.
    # Ranking the high fibre directly at h=0 needs only seven bits.
    box=[(1,1)]*9
    for x in product(range(2),repeat=9):trial(box,list(x),0,2)
    print('PASS 512 words, 7-bit arbitrary tags vs 8 visible bits under projection')


if __name__=='__main__':examples()
