from pathlib import Path
src=Path('../denominators/quadratic/probe3.py').read_text()
exec(src[:src.index('def cyclic(')])
S=np.array([np.roll(np.array(a),i) for a in [[2,1,0,0,0],[1,1,0,1,0]] for i in range(5)],float)
Q=np.zeros((5,15))
for t in range(5):
 for i,j,c in [(0,0,4),(0,1,-8),(4,0,-2),(0,2,-5),(1,3,3),(2,4,3),(3,0,1),(4,1,-3)]:
  Q[t,I[2][tuple(sorted(((t+i)%5,(t+j)%5)))]]=c
mode,q=residual(S,Q)
print(mode)
if q is None:quit()
J=np.einsum('ip,pqt,jt->ijq',S,grad,Q)
N=np.array([null(j.T)[0] for j in J])
print(N)
_,roots=q
def test(Y):
 Y=np.asarray(Y)
 X,M,G=roots(Y)
 ix=M.max(1).argmin()
 print('real points',Counter((M>-1.e9).sum(1)),'inside points',Counter((M>=-1).sum(1)),'n good',G.sum())
 print('best',M[ix],Y[ix],X[ix],G[ix])
 return X,M,G
if __name__=='__main__':
 test(np.random.default_rng(42).normal(size=(1000,5)))
 test(np.stack([null(N[list(A)])[0] for A in choose(range(10),4)]))
