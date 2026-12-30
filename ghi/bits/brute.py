"""Independent finite tests for the two odd factors. Standard library only."""
from pathlib import Path
import sys,random
sys.path.insert(0,str(Path(__file__).resolve().parent))
import layers as t
import pair
import conditional as c
import io
from collections import defaultdict

def signed(mask,n):
    # Direct binary subset sums, with no carry automaton.
    sums=1
    for j in range(2*n):
        if (mask>>j)&1:
            w=(1 if j%2==0 else 3)<<(j//2)
            step=sums<<w
            if sums&step:return False
            sums|=step
    return True

def split(mask,n):
    return tuple(sum(1<<j for j in range(n) if mask>>(2*j+b)&1) for b in (0,1))

def brute(n):
    best=bytearray(4**n)
    for m in range(1,len(best)):
        if signed(m,n):best[m]=m.bit_count()
        else:best[m]=max(best[m^(1<<j)] for j in range(2*n) if m&(1<<j))
    total=0
    for m,count in enumerate(best):
        a,b=split(m,n)
        x,y=t.select(a,b)
        assert x.bit_count()+y.bit_count()==count
        assert not x&~a and not y&~b
        assert pair.separated(a,b)==(count==m.bit_count())
        assert pair.optimum(a,b)==count and pair.separated(x,y)
        if n>5:continue
        i=x
        while True:
            j=y
            while True:
                assert t.decode(x,y,i+3*j)==(i,j)
                total+=1
                if not j:break
                j=(j-1)&y
            if not i:break
            i=(i-1)&x
    print('PASS all',len(best),'supports,',n,'levels, maximum',max(best))
    if n<=5: print('PASS all',total,'decoding instances at',n,'levels')

def examples():
    # m=(1,3), lengths (4,3); plane 0..3 has both kinds except at 3.
    a,b=t.select(15,7)
    assert a.bit_count()+b.bit_count()==4
    L=[(x,y) for x in range(16) for y in range(8) if x+3*y==6]
    assert L==[(0,2),(3,1),(6,0)] and len({y&3 for x,y in L})==3
    assert [(x,y) for x,y in L if y&1]==[(3,1)]
    print('PASS three different erasure counts 4, 5, 6 for the three scopes')
    assert pair.optimum(3,3)==3 and not pair.separated(3,1) and pair.separated(3,2)
    assert t.select(3,3)==(3,2)
    print('PASS size alone does not determine uniqueness on the four-bit example')
    for mask in range(256):
        for x in range(256,512):
            y=t.drop(x,mask)
            assert y.bit_length()+mask.bit_count()==x.bit_length()
            assert t.scatter(y,mask)==x&~mask
    print('PASS 65536 field permutations, all masks for eight writable bits')
    r=random.Random(243)
    for _ in range(5000):
        m=[r.choice([1,2,3,4,6,8,12,24]) for _ in range(r.randrange(1,45))]
        w=[r.randrange(0,64) for c in m]
        q=[(1<<n)+r.getrandbits(n) for n in w]
        x,y,s=t.plan([n+1 for n in w],m)
        lost=sum(m[i]*(q[i]&z) for i,z,_,_ in s)
        a,b=t.decode(x,y,lost)
        for i,z,odd,h in s:
            d=t.scatter(t.drop(q[i],z),z)
            assert d|(((a if odd==1 else b)>>h)&z)==q[i]
    print('PASS 5000 varied coefficient rosters, widths through 63 bits')
def fibres():
    cases=points=blocks=0
    for A in range(1,11):
        for B in range(1,11):
            for X in (1,2,3,4,8,13,16):
                for Y in (1,2,3,4,7,8,16):
                    rows=defaultdict(list)
                    for x in range(X):
                        for y in range(Y):
                            rows[A*x+B*y].append((x,y))
                    assert max(map(len,rows.values()))==c.worst(A,B,X,Y)
                    for z,actual in rows.items():
                        start,step,n=c.interval(A,B,X,Y,z)
                        assert [(start+i*step,(z-A*(start+i*step))//B) for i in range(n)]==actual
                        cases+=1;points+=n
    print('PASS 4900 boxes,',cases,'nonempty fibres and',points,'points')
    rnd=random.Random(8971)
    for count in (1,2,15,32,63,254,255,256):
        for _ in range(125):
            ns=[1+rnd.getrandbits(rnd.randrange(0,55)) for _ in range(count)]
            digits=[rnd.randrange(n) for n in ns]
            raw=c.pack(zip(ns,digits,strict=True))
            assert c.unpack(ns,io.BytesIO(raw))==digits
            blocks+=1
    print('PASS',blocks,'mixed-radix tests, including 256-digit blocks')
    assert c.pack([(1,0)]*256)==b'' and c.unpack([1]*256,io.BytesIO())==[0]*256
    assert {int.from_bytes(c.pack([(2,x),(5,y),(3,z)]),'little')
            for x in range(2) for y in range(5) for z in range(3)}==set(range(30))
    print('PASS zero-bit and exhaustive 2 x 5 x 3 blocks')

if __name__=='__main__':
    assert __debug__ and sys.version_info>=(3,11)
    examples()
    fibres()
    brute(5)
    brute(9)

