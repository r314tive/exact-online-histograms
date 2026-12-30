from pathlib import Path
import runpy, os, sys
assert __debug__ and sys.flags.isolated
refpath=Path(__file__).resolve().parents[2]
g=runpy.run_path(str(refpath/'common/rows.py'))
globals().update({k:v for k,v in g.items()if not k.startswith('__')})
import json,gzip
first,middle,last=json.loads(gzip.decompress((refpath/'stop-seven/split-16-3.json.gz').read_bytes()))[0]['layers']
supp={}
for l in range(188):
    supp[l]=set.intersection(*(sp[s,b] for s,row0 in enumerate(middle)for b,w in enumerate([row0['next_skip'],*row0['next_read']],-1)if str(l)in w))
    assert supp[l]
def reach(r,c):
    out=Counter({int(k):Q(x)for k,x in r['next_skip'].items()})
    out.update({int(k):Q(x)for k,x in r['next_read'][c].items()})
    return out
Trows={}
for firstrow in first:
  for c in A:
    mu=reach(firstrow,c)
    for b in A:
      t=Counter()
      for s,x in mu.items():
        for l,y in reach(middle[s],b).items():t[l]+=x*y
      Trows[tuple(sorted(t.items()))]=t
print('rows',len(Trows),'vars',sum(map(len,supp.values())))
var={a:i for i,a in enumerate((l,c,v)for l,k in supp.items()for c,v in sorted(k))}
eqs=[]
for l,k in supp.items():
    for a0 in A:
        eqs.append({var[l,c,v]:1 for c,v in k if c in(-1,-2,a0)})
for t in Trows.values():
    rows=defaultdict(Counter)
    for l,x in t.items():
        for c,v in supp[l]:
            if c==-2:
                for a0 in A:rows[a0,v][var[l,c,v]]+=x
                rows['preparation'][var[l,c,v]]+=x
            else:rows[c,v][var[l,c,v]]+=x
    eqs.extend(rows.values())
b=face['Basis']()
rank=b.fill(eqs)
print('equations',len(eqs),'rank',rank,'kernel',len(var)-rank)
def rowof(l,c,v):return {var[l,c,v]:1}if(l,c,v)in var else{}
for i in I:
  for l in [162+5*i,163+5*i,165+5*i]:
    print('label',l,'T0',b.reduce(lin(*[(1,rowof(l,0,word(0,0,0,j)))for j in notin(i)])),'U0',b.reduce(rowof(l,0,U[i])))
print('E1 F0,T forced',not b.reduce(lin(*[(1,rowof(167,0,word(0,0,0,j)))for j in notin(1)])))
print('excluded movements')
for l in range(188):
 if any(b.reduce({k:1}) for (r,c,v),k in var.items()if r==l):print(l,end=' ')
print()
