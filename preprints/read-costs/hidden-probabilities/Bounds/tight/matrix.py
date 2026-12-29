"""Choose an ordered filtration of observed pasts and elementary tests."""
from itertools import product
from math import comb,prod
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).parent.parent))
from generate import compositions
def data(D=15):
    first=D-8
    histories=[]
    for t in range(4):histories.extend(compositions(t,5))
    qs=[('h',0,1,(x[0]+1,)+x[1:]) for x in histories]
    for T in (first,8,9) if D==15 else (first,7,8,9):
        ts=range(4,T+1) if T==first else [T]
        for s in range(6):
            for b in compositions(s,4):
                if T==first:
                    if s<5:qs.append(('h',1,1,(4-s,b[0]+1)+b[1:]))
                    qs.extend(('h',0 if s else 1,j,(5-s,)+b) for j in range(1,T-3))
                else:qs.append(('h',0 if s else 1,T-4,(5-s,)+b))
                for t in ts:
                    if t>=s:histories.append((t-s,)+b)
        for t in ts:
            for x in compositions(t,5):
                if t-x[0]>5:histories.append(x)
    assert len(set(qs))==len(qs)==756 and len(set(histories))==len(histories)==2002
    for j in range(8):
        for x in compositions(j,5):qs.append(('s',0,j+1,x))
    assert len(qs)==1548
    return histories,qs

if __name__=='__main__':
    D=int(sys.argv[1]) if len(sys.argv)>1 else 15
    histories,qs=data(D)
    print(D,len(histories),len(qs))
    for x in histories:print(*x)
    for k,i,j,v in qs:print(k,i,j,*v)
