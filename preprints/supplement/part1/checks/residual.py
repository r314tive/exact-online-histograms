"""Recompute the two-step residual capacity directly for 9,833 count vectors."""
from finite import parts,price
if not __debug__: raise RuntimeError("Run with assertions enabled")

def common(rows):
    rows=iter(rows)
    out=next(rows).copy()
    for row in rows:
        out={g:min(v,row[g]) for g,v in out.items() if g in row}
        if not out:
            break
    return out

def capacity(c):
    k,m=sum(c),len(c)
    M=range(m)
    # Store g-c as a signed base-5 integer. Each digit belongs to [-2,2].
    # We enumerate pairs omitted from the enlarged population.
    z=[5**j for j in M]
    rows=[[None]*m for j in M]
    for v in M:
        for u in range(v+1):
            n=list(c)
            n[v]+=1
            n[u]+=1
            delta=z[u]+z[v]
            law={}
            for i,a in enumerate(n):
                if a>1:
                    law[delta-z[i]*2]=a*(a-1)
                if a:
                    for j in range(i):
                        if n[j]:
                            law[delta-z[i]-z[j]]=2*a*n[j]
            assert sum(law.values())==(k+1)*(k+2)
            rows[u][v]=rows[v][u]=law
    G=[common(line) for line in rows]
    both=common(G)
    assert both=={0:(min(c)+1)*(min(c)+2)}
    cap=[]
    for v in M:
        # Componentwise minimum over u of L_uv - G_u.
        candidates=common(rows[v])
        cap.append(sum(min(rows[v][u][g]-G[u].get(g,0) for u in M) for g in candidates))
    skip1=(k+2)*(min(c)+1)
    return max(0,skip1-sum(both.values())-min(cap))

total=0
for k in range(1,17):
    for m in range(2,k+3):
        value=0
        for c in parts(k,m):
            a=capacity(c)
            assert a==price(c), (c,a,price(c))
            value=max(value,a)
            total+=1
        crit=m<=k and (k==m+1 or k>2*max(0,m-1-(k-m+1)//2))
        assert bool(value)==crit
assert total==9833
print("PASS direct residual capacities and sign criterion",total)
