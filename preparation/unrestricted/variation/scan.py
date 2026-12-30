from pathlib import Path
from itertools import permutations, combinations, product
from collections import Counter
import runpy,sys
env=runpy.run_path(str(Path(__file__).with_name('envelope.py')))
globals().update({k:v for k,v in env.items()if not k.startswith('_')})
home=Path(__file__).resolve().parent
def bit(S):
    return sum(1<<j for j in S)
subsets=tuple((j,) for j in I)+tuple(rest(j) for j in I)+E
labels=['u'+str(j) for j in I]+['w'+str(j) for j in I]+['v'+str(i)+str(j) for i,j in E]
def mask(a):
    return bit(i for i,v in enumerate(a[1:]) if v)
def fmt(a):
    return '+'.join((str(t) if t!=1 else '')+l for l,t in zip(labels,a[1:]) if t)+'>='+str(-a[0])
def relabel(p):
    def rename(T):return tuple(sorted(p[t-1] for t in T))
    mapping=tuple(subsets.index(rename(T)) for T in subsets)
    def rename_row(a):
        b=[a[0]]+[0]*14
        for j,v in enumerate(a[1:]):b[mapping[j]+1]=v
        return tuple(b)
    return rename,rename_row
perm=[relabel(p) for p in permutations(I)]
def sets(g):
    return tuple(choose(I,g))
def inequalities(g):
    raw=(home/'halfspaces.txt').read_text(encoding='ascii')
    basic={tuple(map(int,t.split()[2:])) for t in raw.splitlines() if t.startswith('ROW '+str(g)+' ')}
    assert len(basic)==[0,20,30,96,67][g]
    allsets=sets(g)
    rows={}
    for rename,change in perm:
        m=1<<allsets.index(rename(allsets[0]))
        for f in basic:
            k=change(f)
            rows[k]=rows.get(k,0)|m
    assert all(sum(bool(m&(1<<i)) for m in rows.values())==len(basic) for i in range(len(allsets)))
    return rows
def evalrow(a,t):
    return a[0]+sum(k*x for k,x in zip(a[1:],t))
def locate(t,g,rows):
    n=len(sets(g))
    table={0:0}
    last=0
    chosen=()
    for f,m in rows.items():
        if evalrow(f,t)>=0:continue
        support=mask(f)
        last|=m
        for p,q in list(table.items()):
            v=p|support
            if (v.bit_count()<14):
                table[v]=table.get(v,0)|q|m
    if last!=2**n-1:return -1
    return min((v.bit_count() for v,m in table.items() if m==last),default=14)
if __name__=='__main__':
    for g in range(1,5):
        rows=inequalities(g)
        print(g,len(rows),flush=True)
        for f,m in rows.items():
            if f==max(ch(f) for rn,ch in perm):
                print(f'{m.bit_count()}G/{mask(f).bit_count()}D',fmt(f))
