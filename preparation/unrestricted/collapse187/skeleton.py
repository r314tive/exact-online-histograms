"""Necessary dimension, support and sign conditions. No numerical probabilities."""
from collections import Counter
from itertools import combinations as choose, combinations_with_replacement as bags, permutations, product
assert __debug__
V=frozenset(range(4)); r=0
E=frozenset(choose(V,2))
def edge(i,j):return tuple(sorted((i,j)))
def subsets(S,k=4):
    return [frozenset(s)for n in range(min(len(S),k)+1)for s in choose(sorted(S),n)]
def name(rows):
    return '.'.join(''.join(map(str,sorted(row)))or '-'for row in rows)or '-'
def shapes(two):
    syms=list(permutations(V)) if two else [(r,*p)for p in permutations(V-{r})]
    for z in range(1,5):
        for A in subsets(E,6-z):
            for d in product(range(4),repeat=4):
                D=sum(d)+len(A)
                if D+z>6 or D<2+max(d):continue
                for W in bags(subsets(V,2),z):
                    t=d,sorted(A),sorted(map(sorted,W))
                    if any((tuple(d[p.index(i)]for i in V),sorted(edge(p[a],p[b])for a,b in A),sorted(sorted(p[x]for x in w)for w in W))<t for p in syms):continue
                    yield A,d,W,D
def analyze(A,d,W,D,two):
    z=len(W); B=E-A
    C={i for i in V if d[i]}
    clean=V-set().union(*W)
    unit=bool(clean)
    force=[{i for i in V-{j}if not any(j in w and i not in w for w in W)}for j in V]
    if unit and any(not C.intersection(e)for e in B):return
    if not two and not d[r] and clean-{r}:return
    for i,j,k in permutations(V,3):
        if any(edge(a,b)in A for a,b in choose((i,j,k),2)):continue
        if d[i]==d[j]==1 and k in clean and i in force[j]and j in force[i]:return
        if z==1 and k not in C and d[i]==1:return
    opts=[]
    for j in V:
        if sum(i in C or any(i in e for e in A)for i in V-{j})<2:return
        cand={i for i in V-{j}if (i in C or edge(j,i)in A)and (two or i!=r or i in C)}
        if not cand or not force[j]<=cand:return
        opts.append(cand)
    for K in product(*(subsets(V-{i},d[i])for i in V),subsets(V,6-z-D)):
        R=[];needs=[];small=[]
        for j in V:
            dims={i:d[i]-len(K[i]-{j})for i in V-{j}}
            if len(A)+sum(dims.values())<2:break
            vis={i for i in dims if dims[i]}
            if sum(i in vis or any(i in e for e in A)for i in V-{j})<2:break
            possible={i for i in opts[j]if (i in vis or edge(j,i)in A)and (two or i!=r or i in vis)}
            if not force[j]<=possible:break
            req={e for e in B if j not in e and all(j not in K[k]for k in (*e,4))}
            needs.append(req)
            if any(not (vis&set(e)) and not any(j in w and not w.intersection(e)for w in W)for e in req):break
            weak={i:next(k for k in e if i!=k) for i in possible-vis for e in sorted(req)if i in e}
            small.append(weak)
            n=len(req)
            target=9+3*n-(2 if n and not two else 0)
            gs=[]
            for g in subsets(possible):
                if not g or two and g.intersection(weak):continue
                if 9*len(g-weak.keys())+3*len(g&weak.keys())<target:continue
                if not two and 9*len(g-weak.keys())+3*len({i==r for i in g&weak.keys()})<target:continue
                if len(g)==1:
                    i=next(iter(g))
                    if unit and d[i]==1 and edge(i,j)in B and any(edge(i,k)in B for k in V-C-{j}):continue
                gs.append(g)
            if not gs:break
            R.append(gs)
        if len(R)!=4:continue
        for g in product(*R):
            anchors=[{j for j in V-{i} if edge(i,j)in B and i in g[j]|force[j]} for i in V]
            if any(d[i]==d[k]==1 and i in anchors[k]and k in anchors[i] and clean & anchors[i]&anchors[k]for i,k in B):continue
            if not two:
                # Bound sums of coordinate minima using two disjoint budgets of one.
                cost=Counter();lhs=0
                for j in V:
                    n=len(needs[j])
                    t=9*(1-len(g[j]-small[j].keys()))+3*n
                    if t<=0:continue
                    lhs+=t
                    for i,k in needs[j]:
                        cost[i,k]+=1;cost[k,i]+=1
                    for i in g[j]&small[j].keys():cost[i,small[j][i]]+=3
                if lhs>sum(max([0]+[v for (i,k),v in cost.items()if (i==r)==side]) for side in (True,False)):continue
            big=[]
            for j in V:
                n=len(needs[j])
                target=9+3*n-(2 if n else 0)
                count=len(g[j]) if two else min(h for h in range(len(g[j])+1)if 6*h+3*len(g[j])>=target)
                big.append(list(choose(g[j]-small[j].keys(),count)))
            for high in product(*big):
                pos={i for i in V if d[i]==1 and any(i in high[j] and edge(i,j)in B and j not in K[i] and j not in K[4]for j in V)}
                coupled=[(i,k)for i,k in B if i in pos and k in pos and (k in anchors[i]or i in anchors[k])]
                if any(clean&anchors[i]&anchors[k]for i,k in coupled):continue
                if unit and any(edge(i,b)in B and edge(k,b)in B for i,k in coupled for b in V-C):continue
                if any(i in pos and k in pos and i in anchors[k]and k in anchors[i]and edge(i,j)in B and edge(k,j)in B and not any(j in w and i not in w and k not in w for w in W)for j in V for i,k in needs[j]):continue
                if any(w=={i,j}and all(sum(x in u for u in W)==1 for x in w) and all(edge(x,y)in B for x,y in choose((i,j,k),2))for w in W for i,j,k in permutations(pos,3)):continue
                yield K,g,pos
def run(two=False):
    ncases=Counter(); shapes_n=0
    for A,d,W,D in shapes(two):
        shapes_n+=1
        for K,g,pos in analyze(A,d,W,D,two):
            tag=(len(W),name(sorted(A)),''.join(map(str,d)),name(W),name(K))
            ncases[tag]+=1
    print('two',two,'shapes',shapes_n,'retained',len(ncases),'assignments',sum(ncases.values()))
    for t,n in sorted(ncases.items()):print(*t,n)
    expected={(1,'01','0022','23','-.-.3.2.-'):1,
              (1,'01.23','0111','23','-.-.-.-.-'):4} if two else {
              (1,'01.23','1011','23','-.-.-.-.-'):18,
              (1,'02.13','1011','02','-.-.-.-.-'):18,
              (1,'12','2002','03','3.-.-.0.-'):4}
    assert shapes_n==(5025 if two else 18210) and dict(ncases)==expected
if __name__=='__main__':
    run()
    run(True)
