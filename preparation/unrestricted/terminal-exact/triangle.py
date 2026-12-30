"""Convert the labelled 152-pivot witness into two exact support problems for Lean."""
from pathlib import Path
from itertools import combinations_with_replacement
from fractions import Fraction as Q
import csv,sys,json,hashlib
if not __debug__:raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
raw=(here.parent/'refute180/step186/one186.json').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='e93881c99dbe4054641aba09d90e3a199b53bd35d1567f0912b26860ef637e08'
d=json.loads(raw)
a,b,c=d['layers']
file=here.parent/'readwe02/triangular.csv'
assert hashlib.sha256(file.read_bytes()).hexdigest()=='46c99648b07f1631f219597d89e2c638625c84e079c88b5816a9ade5e403bd02'
with file.open() as f:
    cert=[(int(w['label']),int(w['state']),w['branch'])for w in csv.DictReader(f)]
J=set(range(153))-{49}
order={i:j for j,(i,s,u)in enumerate(cert)}
assert set(order)==J and len(order)==len(cert)==len({(s,u)for i,s,u in cert})==152
T=[];L=[];P=[]
for i,s,u in cert:
    vec=b[s]['next_skip']if u=='*'else b[s]['next_read'][int(u)]
    assert all(0<Q(v)<=1 for v in vec.values())
    supp=sorted(order[int(k)]for k in vec)
    assert supp[-1]==order[i]
    T.append(supp)
    if i>=126:P.append(order[i])
# The first 126 rows contain one distinct skip each. Select an old part
# from each preparation-only row as its pivot. The full membership pattern
# of the remaining entries is checked by the symbolic law verifier.
A=range(5)
Y=list(combinations_with_replacement(A,5));V=list(combinations_with_replacement(A,4))
ind={(w,x):str(Y.index(tuple(sorted((*w,x)))))for x in A for w in V}
def prepared(v):
    return {w:m for w in V if (m:=min(Q(v['read'][x].get(ind[w,x],0))for x in A))}
prep={i:prepared(c[i])for i in J}
chosen={i:min(row)for i,row in prep.items()if i>=126}
assert len(P)==len(set(chosen.values()))==27
for i,s,u in cert:
    assert not c[i]['skip']if i>=126 else set(c[i]['skip'])=={str(i)} and Q(c[i]['skip'][str(i)])>0
    assert sum(map(Q,c[i]['skip'].values()))+sum(prep[i].values())==1
    row=[order[int(k)]for k in c[i]['skip']]
    row+= [order[j]for j,w in chosen.items()if w in prep[i]]
    assert order[i] in row and all(j==order[i]or(j in P and order[i]not in P) for j in row)
    L.append(sorted(row))
def matrix(name,v):
    return 'def '+name+' : List (List ℕ) := [\n  '+',\n  '.join(map(str,v))+'\n]\n'
text=matrix('transition',T)+'\n'+matrix('responses',L)+'\ndef primary : List ℕ := '+str(P)+'\n'
target=here/'lean/Staircase.lean'
if '--preview' in sys.argv:sys.stdout.write(text)
else:
    assert target.read_text(encoding='utf-8').count(text)==1
    print('PASS 152 transition pivots, 125 distinct skips + 27 single preparation pivots')
    print('PASS support edges',sum(map(len,T)),sum(map(len,L)),'SHA256',hashlib.sha256(text.encode()).hexdigest())
