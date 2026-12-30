"""Alternative short construction. Emit all 716 rational systems as exact integers."""
import sys
import json
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import verify as v
from verify import C, P, V, CR, rank, kernel, matrix, orbit, dot, coeff, primitive

def lift(B,outputs):
    B=tuple(B)
    A=B[:8]
    p,q=P[B[8]],P[B[9]]
    h=kernel(matrix(A))[0]
    assert dot(h,p) and dot(h,q)
    s=(1,)*5
    def move(f,u):
        return primitive([dot(h,u)*a-dot(f,u)*b for a,b in zip(f,h)])
    net=v.products(A,[h])
    for f,g in net:
        if rank([f,g,h,s])!=3: continue
        F,G=move(f,p),move(g,q)
        if dot(F,q)*dot(G,p): break
    else: raise AssertionError('No parallel pair')
    W=kernel([f,g,h])
    assert len(W)==2 and all(sum(d)==0 for d in W)
    eta,=kernel([p,q,*W])
    assert rank([h,eta])==2
    assert all(dot(f,z)==dot(g,z)==dot(F,z)==dot(G,z)==0 for z in W)
    L=[]
    for i in range(2):
        L.append(next(a for a in kernel([p,q,W[1-i]]) if dot(a,W[i])))
    assert all(abs(dot(L[i],W[i]))>=1 for i in range(2))
    basis=[coeff(F,G)]
    null=[coeff(h,e) for e in zip(*[tuple(int(i==j) for i in range(5)) for j in range(5)])]
    for f0,g0 in net:
        Q=coeff(move(f0,p),move(g0,q))
        if rank(null+basis+[Q])>5+len(basis): basis.append(Q)
        if len(basis)==3: break
    assert len(basis)==3 and rank(null+basis)==8
    for Q in basis:
        assert all(dot(V[i],Q)==0 for i in B)
    D=max(abs(a)+abs(b) for a,b in zip(*W))
    M=1+10*D*max(sum(map(abs,Q)) for Q in basis[1:])
    forms=[coeff(h,eta),basis[0]]
    for Q,a in zip(basis[1:],L):
        forms.append(primitive([x+M*y for x,y in zip(Q,coeff(h,a))]))
    outputs.append([B,forms,'parallel'])
    print('parallel',v.points(B),'h',h,'F',F,'G',G,'D',D,'M',M,flush=True)

def split_or_lift(B,outputs):
    T=v.split(B)
    if T:
        outputs.append([B,[coeff(u,w) for u,w in T],'split'])
    elif len(outputs)<698:
        lift(B,outputs)
    else:
        v.pentagon(B)
        E=[tuple(int(i==j) for i in range(5)) for j in (0,3,2,1,4)]
        R=[coeff(E[i],E[(i+1)%5]) for i in range(5)]
        forms=[tuple(dot(c,d) for d in zip(*R)) for c in
               [(2,1,-3,0,0),(-1,0,3,3,0),(1,0,-2,0,1)]]
        forms.append(tuple(4 if i==j else -10 for i,j in CR(range(5),2)))
        outputs.append([B,forms,'pentagon'])

if __name__=='__main__':
    v.hs={k:v.sections(k) for k in (2,3,4)}
    v.banned=[(2*k-1,set(L)) for k in (2,3) for L in v.hs[k]]
    outputs=[]
    seen=set()
    for B in v.supports(4):
        h=kernel(matrix(B))[0]
        for U in C([i for i,p in enumerate(P) if dot(p,h)],2):
            if not v.admissible(B+U): continue
            orbit_id=min(orbit(B+U))
            if orbit_id in seen: continue
            seen.add(orbit_id)
            split_or_lift(B+U,outputs)
    assert len(outputs)==698
    print('octad',v.Counter(o[-1] for o in outputs),flush=True)
    for B in v.supports(5): split_or_lift(B,outputs)
    assert len({min(orbit(B)) for B,_,_ in outputs})==len(outputs)==716
    with open('systems.jsonl','x') as out:
        for B,forms,mode in outputs:
            assert len(forms)==rank(forms)==4 and all(len(f)==15 for f in forms)
            assert all(dot(V[i],f)==0 for i in B for f in forms)
            print(json.dumps([matrix(B),forms,mode],separators=(',',':')),file=out)
    print('all',v.Counter(o[-1] for o in outputs),'PASS')
