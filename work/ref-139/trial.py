from pathlib import Path
w=Path(__file__).resolve().parents[1]
file=w/'ref-upper-degree/replay.py'
exec(compile(file.read_text().split('for h in (F(29,4),F(0)):')[0],str(file),'exec'),globals())
def recode(c,d,v):
 z=Counter({(k,y):x for (k,y),x in v.items()if k!=0})
 for (k,y),x in v.items():
    if k==c or k==d:z[0,'0'+y.replace(str(k),'',1)]+=x/2
 return z
h=F(0)
arch={p:machine(p,1,1,0,h)for p in I}
for c,d in combinations(I,2):
 print('sources',c,d)
 for l in range(189):
    f=[recode(c,d,arch[p][l])for p in I]
    pos=[p for p in I if prep(f[p-1])!=prep(arch[p][l])]
    if pos:print('prepared mismatch',l,pos)
    for p in I:check(f[p-1])
    v=[observe(x,0)for x in f]
    tvp=max(tv(a,b)for a,b in combinations(v,2))
    if tvp>F(1,7):print('FAIL Lp',l,tvp)
