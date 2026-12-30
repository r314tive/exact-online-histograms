"""Directed choices in the exceptional graph in Section 3."""
from itertools import product,combinations
from collections import Counter
if not __debug__:raise SystemExit('enable assertions')
I=set(range(1,5)); E=list(combinations(sorted(I),2))
stats=Counter()
for bits in product(range(2),repeat=len(E)):
    edges={e for b,e in zip(bits,E) if b}
    if len(edges)<3:continue
    neigh={i:[j for j in sorted(I-{i}) if tuple(sorted((i,j))) in edges] for i in I}
    if not all(neigh.values()):continue
    for root in sorted(I):
        # root has positive rho, hence must have at least three diagonal labels.
        best=4
        for items in product(*(neigh[i] for i in sorted(I))):
            dest=dict(zip(sorted(I),items))
            overlaps=sum(dest[dest[i]]==i for i in I-{root})
            best=min(best,overlaps)
        assert best==int(len(edges)==3)
        stats[len(edges),best]+=1
print('PASS all incident masks, each root. (edge count, maximum necessary overlaps):',dict(stats))
