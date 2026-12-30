from pathlib import Path
import runpy
b=runpy.run_path(str(Path(__file__).with_name('face.py')))
globals().update({k:v for k,v in b.items() if not k.startswith('__')})
for ed in sorted(shared):
 print('EDGE',short(ed))
 pairs=set()
 for w in pure:
    if ed not in foot(w):continue
    D=(-2,ed)
    a0=[c for c in sp[w] if (c==D or c[0]==-1 and ed in combinations(c[1],4))and (c[0]==-2 or len(set(c[1]))==3)]
    def co(c,j):
        v=a(1,j)
        if c==(-2,v):return 3
        if c[0]!=-1 or v not in combinations(c[1],4):return 0
        return -max(c[1].count(k)for k in A if word(*v,k)==c[1])
    a1=[c for c in sp[w] if co(c,3)!=co(c,4) and not(c[0]==-1 and any(x!=ed and x in combinations(c[1],4) for x in shared))]
    for x in a0:
        for y in a1:pairs.add((fmt(x),fmt(y)))
 print(sorted(pairs))
for j in notin(1):
 print(j,'h',support(h(j)))
