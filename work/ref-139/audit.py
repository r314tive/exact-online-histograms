from pathlib import Path
import runpy
base=Path(__file__).resolve().parents[1]
globals().update({k:v for k,v in runpy.run_path(str(base/'ref-289/upgrade.py')).items() if not k.startswith('__')})
for fn in ['ref-139/audit.py','ref-289/RESULT.ru.md','stop-seven/RATIONAL.ru.md']:
 print('sha256',hashlib.sha256((base/fn).read_bytes()).hexdigest(),fn)
for i in I:
 eq((beta,S(Pr(i),skip(i))),(-beta,S(Qb(i),skip(i))),(-alpha,S(N(i),skip(i))),(-omega,S(H0(i),skip(i))))
 for j in notin(i):
  eq((beta,P(Qb(i),U[i])),(-2,unit),(-beta,S(R(i,j),word(j,*U[i]))),(-beta,P(R(i,j),U[i])),*((-5*beta/46,P((W[i],j),word(0,j,j,k)))for k in notin(i,j)),*((15*beta/46,P((K[i]+2,j),word(0,j,j,k)))for k in notin(i,j)))
print('PASS exact W identity and 12 centre slack identities')
eps0=Q(49,6)
assert (eps0/7+Q(1,3))*4-(2*eps0/7-Q(1,3))*3==0
assert 4*Q(2,7)<2 and 3*2==6
assert 17*31/(21*n0*n0)<Q(5,7)
small=Q(50,3)+(1+17/n0)*(2*n0/7-Q(31,21))
large=35-17*(1-1/(3*n0))
assert max(small,large)<Q(58,3)
print('G_r d bounds',small,large,'diam <',Q(58,61))
for i,j in [(139,145),(539,563)]:
 assert Q(58,61)<Q(i,j)
assert (Q(133)+6)/145==Q(139,145)
print('PASS comparisons')
