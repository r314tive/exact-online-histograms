from itertools import combinations as choose, combinations_with_replacement as cwr
from collections import Counter
import math
I=range(5)
P=[tuple(c.count(i)for i in I)for c in cwr(I,3)]
P.sort(key=lambda x:-x.count(0))
def marked(b):return [v for i,v in enumerate(P)if b>>(34-i)&1]
def tag(v):return ''.join(str(i)for i,k in enumerate(v)for j in range(k))
def describe(b):return ' '.join(map(tag,marked(b)))
if __name__=="__main__":
    import sys
    for b in map(int,sys.argv[1:]):print(b,describe(b))
