"""Assemble the minimum-width realization for any rational profile.
Uses integers.py, the archived six-letter table and three certificate families.
"""
from pathlib import Path
from contextlib import redirect_stdout
from itertools import permutations,combinations,product
import sys,runpy,argparse
if not __debug__:raise SystemExit('enable assertions')
source=Path(__file__).with_name('integers.py')
engine=runpy.run_path(str(source))
globals().update({k:engine[k] for k in ('get','Q','A','I','Y','index','measure','verify','load','interpolate','unit','bar','save')})

def index_permutation(perm):
    return [index[tuple(sorted(perm[i]for i in w))]for w in Y]
def signatures(base):
    S=[{} for _ in range(179)]
    for j,row in enumerate(base['layers'][0]):
        for c in A:
            for d in (row['next_skip'],row['next_read'][c]):
                for k,v in measure(d,179).items():S[k][j,c]=S[k].get((j,c),0)+v
    preimage={frozenset(m.items()):s for s,m in enumerate(S)}
    assert len(preimage)==179 and all(S)
    for perm0 in permutations(I):
        p=(0,*perm0);e=index_permutation(p)
        inv=tuple(preimage[frozenset(((e[j],p[c]),v) for (j,c),v in m.items())] for m in S)
        assert sorted(inv)==list(range(179))
        yield p,tuple(e),inv
def rename(doc,perm,e,inv):
    # The first layer is preserved byte for byte under canonical JSON.
    def raw(row):return {str(e[int(k)]):v for k,v in row.items()}
    def renumber(row):
        out={'skip':raw(row['skip']),'read':[None]*5}
        for c in A:out['read'][perm[c]]=raw(row['read'][c])
        if 'next_skip'in row:
            out['next_skip']=row['next_skip']
            out['next_read']=[None]*5
            for c in A:out['next_read'][perm[c]]=row['next_read'][c]
        return out
    layer=[None]*179
    for s,t in enumerate(inv):layer[t]=renumber(doc['layers'][1][s])
    return {'k':5,'layers':[doc['layers'][0],layer,[renumber(row) for row in doc['layers'][-1]]]}
class Witness:
    def __init__(self):
        self.base=engine['original']()
        self.sig={p:(e,i)for p,e,i in signatures(self.base)}
        assert len(self.sig)==24
        self.data={}
    def table(self,name):
        if name not in self.data:self.data[name]=load(name,self.base)
        return self.data[name]
    def make(self,p,q):
        assert len(p)==len(q)==4 and min(p+q)>=0 and sum(p)==sum(q)==1
        support=tuple(k for k in I if p[k-1])
        if len(support)==1:seed='staticStar185';original=(2,)
        elif len(support)==2 and max(p)==Q(1,2):seed='staticPath185';original=(1,2)
        else:
            d=interpolate(*self.table('one186'),p,q)
            return d,186
        perm=next(perm for perm in self.sig if tuple(perm[j]for j in original)==support)
        prev=lambda v:tuple(v[perm[j]-1]for j in I)
        d=interpolate(*self.table(seed),prev(p),prev(q))
        return rename(d,perm,*self.sig[perm]),185
    def audit(self):
        for p,(e,inv)in self.sig.items():
            reverse=tuple(p.index(k)for k in A)
            f,opposite=self.sig[reverse]
            assert all(opposite[t]==s for s,t in enumerate(inv))
            assert all(f[t]==s for s,t in enumerate(e))
            for q,(_,j) in self.sig.items():
                comp=tuple(q[p[k]]for k in A)
                assert self.sig[comp][1]==tuple(j[t]for t in inv)
        print('PASS 24 permutations and all 576 products on the 179 signatures')
        special=[unit(i)for i in I]+[tuple(Q(t in e,2)for t in I) for e in combinations(I,2)]
        generic=[bar,(Q(0),Q(1,4),Q(3,4),Q(0)),tuple(Q(i,10)for i in I)]
        count=0
        for p in special+generic:
            tables=[]
            for q in [bar,*map(unit,I)]:
                d,n=self.make(p,q)
                assert n==(185 if p in special else 186)
                assert d['layers'][0]==self.base['layers'][0]
                tables.append(d['layers'][1])
                verify(d,p,q,n);count+=1
            if p in special:assert all(tables[0]==v for v in tables[1:])
            print('PASS all q for',tuple(map(str,p)),'width',n,flush=True)
        assert count==65
        print('PASS all ten special p, all q vertices plus centers, three general controls')

def vector(s):
    try:v=tuple(Q(t) for t in s.split(','))
    except (ValueError,ZeroDivisionError):raise argparse.ArgumentTypeError('bad fraction')
    if len(v)!=4 or min(v)<0 or sum(v)!=1:raise argparse.ArgumentTypeError('expected four nonnegative fractions of sum one')
    return v
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit',type=vector,metavar=('P','Q'),nargs=2,help='two vectors of four comma-separated rational entries')
    args=parser.parse_args()
    if args.emit:
        with redirect_stdout(sys.stderr):
            W=Witness();d,n=W.make(*args.emit)
            verify(d,*args.emit,n)
        sys.stdout.buffer.write(save(d))
    else:Witness().audit()
