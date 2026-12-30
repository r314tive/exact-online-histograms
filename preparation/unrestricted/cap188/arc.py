"""Interpolate [28/3,d*] over Q(d*).  --affine D exports [machine,axes] on stdout."""
from pathlib import Path
from contextlib import redirect_stdout, nullcontext
import runpy, os, sys, json, argparse
assert __debug__
root=Path(__file__).resolve().parent
def certify():
 e=runpy.run_path(str(root/'replay.py'))
 global Q, Dstar, arc, check
 Q,Dstar,check=e['Q'],e['Dstar'],e['check']['verify']
 arc=e['fieldrun'](root.parent/'limit188'/'arc.py')
 lo,hi=Q(28,3),Dstar
 ends=[arc['load'](root/('alg-'+name))for name in ('lo','hi')]
 (L,T,X),(R,V,Y)=ends
 assert L['layers'][0]==R['layers'][0]
 assert all((u['read'],u['skip'])==(v['read'],v['skip']) for u,v in
            zip(L['layers'][1],R['layers'][1],strict=True))
 arc['minima'](ends)
 rates=[Q(1)]*188
 left,right=[arc['metric'](arc['observe'](z))for _,_,z in ends]
 assert left.keys()==right.keys()
 for i in range(188):
  if i in (186,187):
   rates[i]=hi/lo
   assert X[i].keys()==Y[i].keys()
   assert all(X[i][k][0]==Y[i][k][0]for k in X[i])
   # Off the diagonal the individual columns of the pair need not be proportional.
   # The common centred law interpolates linearly on histories and the two
   # deviations there scale as 1/d. See REVIEW.ru.md for the argument.
   for v in arc['combinations_with_replacement'](arc['alphabet'],4):
    for row in (X[i],Y[i]):
     cells=[row.get((c,arc['combo'](v,c)),arc['zero'])for c in arc['alphabet']]
     assert all(x==cells[0]for x in cells)
   assert left[i]==(2/lo,0) and right[i]==(2/hi,0)
  elif X[i]!=Y[i]:
   assert T[i].keys()==V[i].keys()
   s=next(iter(T[i]))
   r=rates[i]=V[i][s]/T[i][s]
   assert r>0 and all(r*t==V[i][k]for k,t in T[i].items())
  for k in X[i].keys()|Y[i].keys():
   assert all(a==rates[i]*b for a,b in zip(X[i].get(k,arc['zero'])[1:],Y[i].get(k,arc['zero'])[1:],strict=True))
  if i in left:
   for j in (0,1):
    assert left[i][j]==rates[i]*right[i][j]
    for d,r in ((lo,Q(1)),(hi,rates[i])):
     assert left[i][j]*(150-4*d if j else d)<=(3 if j else 2)*r
 for i in (167,172,177,182):
  assert (left[i][1],right[i][1])==(3/(150-4*lo),3/(150-4*hi))
 assert all(rates[i]==hi/lo for i in (170,175,180,185,186,187))
 print('PASS 186 ordinary columns or common laws, fixed means on pair, 22 scaled gradients and all TV bounds')
 return (lo,hi),ends,rates
def main():
 parser=argparse.ArgumentParser(description=__doc__)
 parser.add_argument('--affine',metavar='D',help='rational or a|b in Q(d*)')
 args=parser.parse_args()
 with (redirect_stdout(sys.stderr)if args.affine else nullcontext()):
  cert=certify()
  lo,hi=cert[0]
  for d in ([Q(args.affine)] if args.affine else [lo,Q(47,5),hi]):
   assert lo<=d<=hi
   doc,raw=arc['build'](d,cert)
   arc['recover'](arc['decode'](doc,raw),Q(5))
   print('BEGIN d',d,'Lp',2/d,'Lq',3/(150-4*d),flush=True)
   check(doc,raw,2/d,3/(150-4*d))
 if args.affine:print(json.dumps([doc,raw],sort_keys=True,separators=(',',':')))
if __name__=='__main__':main()
