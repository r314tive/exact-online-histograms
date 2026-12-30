"""Verify the four support bounds with integer additions, products and finite enumeration.
Reads only the projected ROW lines and proofs.json. No LP engine. No symmetry pruning.
"""
from pathlib import Path
from itertools import permutations, combinations, product
from functools import cache
from collections import defaultdict
import json,os,platform,time
if not __debug__:raise RuntimeError('Assertions required')
here=Path(__file__).resolve().parent
raw=(here.parent/'halfspaces.txt').read_text()
proofs=json.loads((here/'proofs.json').read_text())
V=range(4);E=list(combinations(V,2))
def image(r,s):
    t=list(r)
    for h in (1,5):
        for i in V:t[h+s[i]]=r[h+i]
    for j,e in enumerate(E):t[9+E.index(tuple(sorted(s[i] for i in e)))]=r[9+j]
    return tuple(t)
def check(g,bound):
    t0=time.monotonic()
    R=[tuple(map(int,t.split()[2:])) for t in raw.splitlines() if t.startswith('ROW '+str(g)+' ')]
    assert len(R)==len(set(R))==(20,30,96,67)[g-1]
    assert all(len(r)==15 and min(r[1:])>=0 and r[0]<0 for r in R)
    groups=list(combinations(V,g));n=len(groups);allgroups=(1<<n)-1
    H0=defaultdict(int)
    for s in permutations(V):
        for r in R:H0[image(r,s)]|=1<<groups.index(tuple(sorted(s[:g])))
    C=sorted(H0);J=range(len(C));index={r:j for j,r in enumerate(C)}
    assert all(sum(bool(m>>i&1)for m in H0.values())==len(R)for i in range(n))
    perms=[[index[image(r,s)]for r in C]for s in permutations(V)]
    assert all(sorted(p)==list(J)for p in perms)
    H=[H0[r]for r in C];K=[sum(1<<j for j,t in enumerate(r[1:])if t)for r in C]
    size=[x.bit_count()for x in H];length=[x.bit_count()for x in K]
    def proofbook(m):
        # A negative ID means its row is strictly violated, a positive ID
        # means nonnegative. Multiplication checks every signed implication.
        book=defaultdict(set)
        data=proofs.get(str(g),{}).get(str(m),[])
        for L in data:
            assert all(type(v)==type(a)==int and a>0 and 1<=abs(v)<=len(C)for v,a in L)
            assert any(v<0 for v,a in L)
            for k in range(15):
                assert sum((a if v>0 else -a)*C[abs(v)-1][k]for v,a in L)<=0
            for p in perms:
                neg=pos=0
                for v,a in L:
                    j=p[abs(v)-1]
                    if v<0:neg|=1<<j
                    elif size[j]<=m:pos|=1<<j  # larger rows automatically hold
                book[neg].add(pos)
        return len(data),book
    @cache
    def exchanges(m,j,X,U,has_m):
        # Remaining rows cover X and use U. Require coverage, a row of size m
        # and a strict decrease in the lexicographic score of the whole cover.
        rank=((U|K[j]).bit_count(),-size[j],length[j])
        return sum(1<<b for b in J if size[b]<=m and (has_m or size[b]==m)
                   and (X|H[b])==allgroups and ((U|K[b]).bit_count(),-size[b],length[b])<rank)
    def cases(m):
        L=[[j for j in J if size[j]<=m and H[j]>>i&1]for i in range(n)]
        if m==1:
            yield from product(*L)
        else:
            for j in J:
                if size[j]==m:
                    for R in product(*(L[i]for i in range(n)if not H[j]>>i&1)):
                        yield (j,*R)
    def ruled_out(book,negative,positive):
        assert not negative&positive
        k=negative
        while k:
            for Y in book.get(k,()):
                if Y&~positive==0:return True
            k=(k-1)&negative
        return False
    for m in sorted(set(size),reverse=True):
        count=checked=0
        nc,book=proofbook(m)
        for A in cases(m):
            count+=1
            scope=0
            for j in A:scope|=K[j]
            if scope.bit_count()<=bound:continue
            if m==1 and n==4:
                a,b,c,d=A
                u,v,w,t=K[a],K[b],K[c],K[d]
                Y=(exchanges(1,a,14,v|w|t,True)|exchanges(1,b,13,u|w|t,True)|
                   exchanges(1,c,11,u|v|t,True)|exchanges(1,d,7,u|v|w,True))
                assert ruled_out(book,(1<<a)|(1<<b)|(1<<c)|(1<<d),Y)
                checked+=1
                continue
            A=set(A);Y=0
            for j in A:
                X=U=0;has_m=False
                for k in A-{j}:X|=H[k];U|=K[k];has_m|=size[k]==m
                if X==allgroups and has_m:break  # deletion improves the score
                Y|=exchanges(m,j,X,U,has_m)
            else:
                assert ruled_out(book,sum(1<<j for j in A),Y)
                checked+=1
        print('G size',g,'max coverage',m,'choices',count,'large irredundant',checked,'certificates',nc,flush=True)
    print('PASS G size',g,'directions',bound,'seconds',round(time.monotonic()-t0,2),flush=True)
if __name__=='__main__':
    print(platform.system(),platform.machine(),platform.python_version(),'nice',os.nice(0) if hasattr(os,'nice') else 'unavailable',flush=True)
    for g,bound in enumerate((13,13,11,7),1):check(g,bound)
    print('PASS 13,13,11,7 for arbitrary nonnegative extrema')
