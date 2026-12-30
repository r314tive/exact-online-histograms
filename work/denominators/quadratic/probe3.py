"""Exploratory residual intersections for five quadrics with ten fixed points.
Use numeric nullspaces to propose examples only. Acceptance must be exact.
"""
import numpy as np
from itertools import combinations as choose,combinations_with_replacement as cwr
from collections import Counter
import os,sys,platform
from math import comb
A=range(5)
D=[list(cwr(A,d)) for d in range(5)]
I=[{m:i for i,m in enumerate(r)} for r in D]
def mul(i,j):
    t=np.zeros((len(D[i]),len(D[j]),len(D[i+j])))
    for p,r in enumerate(D[i]):
        for q,s in enumerate(D[j]):t[p,q,I[i+j][tuple(sorted(r+s))]]=1
    return t
m11,m12,m22=mul(1,1),mul(1,2),mul(2,2)
part=[list(j) for j in zip(*D[2])]
def square(x):return x[:,part[0]]*x[:,part[1]]
grad=m11/np.sum(m11,axis=(0,1))
def null(M,tol=1.e-9):
    u,s,v=np.linalg.svd(M,full_matrices=M.shape[0]<M.shape[1])
    return v[np.count_nonzero(s>tol):]
def residual(S,K=None):
    if K is None:K=null(square(S))
    if K.shape!=(5,15):return 'rank',None
    assert np.linalg.norm(K@square(S).T)<1.e-6
    js=np.einsum('ip,pqt,jt->ijq',S,grad,K)
    if min(np.linalg.matrix_rank(js,tol=1e-8))!=4:return 'singular',None
    if np.linalg.matrix_rank((m12.transpose(0,2,1)@K.T).transpose(0,2,1).reshape(25,35),tol=1e-9)!=25:
        return 'linear syzygy',None
    ker=null((K @ m22.reshape(15,-1)).reshape(75,70).T).reshape((-1,5,15))
    assert ker.shape[0]==15
    def roots(Y):
        # Nine quadrics in the residual ideal, then multiply by the five coordinates.
        Y=np.reshape(Y,(-1,5))
        eq=np.einsum('ijt,kj->kit',ker,Y)
        cub=(eq @ m12.transpose(1,0,2).reshape(15,-1)).reshape(len(Y),-1,35)
        u,s,v=np.linalg.svd(cub,full_matrices=False)
        V=v[:,-6:,:]
        Q=(V @ m12.reshape(-1,35).T).reshape(len(Y),6,5,15)
        H=Q.sum(axis=2)
        R=np.einsum('...ecm,...dm->...ced',Q,H)
        V0=np.einsum('c,...ced->...ed',np.array([.56,-.92,.17,.81,.39]),R)
        H0=R.sum(axis=1)
        good=(s[:,28]>1e-7)&(s[:,29]<1e-8)&(np.linalg.cond(H0)<1e11)
        R[~good]=np.eye(6)
        H0[~good]=np.eye(6)
        v,w=np.linalg.eig(np.linalg.solve(H0,V0))
        v0=(H0@w)
        RR=np.einsum('bcel,blj->bcej',R,w)
        X=np.einsum('bcej,bej->bjc',RR,v0.conjugate()).real
        with np.errstate(divide='ignore',invalid='ignore'):
            X*=3/X.sum(axis=2)[...,None]
            KX=(square(X.reshape(-1,5))@K.T).reshape(len(Y),6,5)
            t=(KX*Y[:,None,:]).sum(axis=2)/(Y**2).sum(axis=1)[:,None]
            err=np.linalg.norm(KX-t[...,None]*Y[:,None,:],axis=2)/np.linalg.norm(KX,axis=2)
            valid=(abs(v.imag)<1e-7)&(abs(t)>1e-7)&(err<1e-5)&good[:,None]
            margin=np.where(valid,X.min(axis=2),-1.e9)
        return X,margin,good
    return 'ok',(K,roots)
def cyclic():
    def orb(a):
        s=[tuple(a[i:]+a[:i])for i in A]
        return s
    T=[(3,0,0,0,0)]
    for i in range(1,5):
        a=[2,0,0,0,0]
        a[i]=1;T.append(tuple(a))
    T.extend([(1,1,1,0,0),(1,1,0,1,0)])
    for i,j in choose(range(7),2):
        yield (i,j),np.array(orb(T[i])+orb(T[j]),float)
def demo(N):
    print(platform.platform(),platform.machine(),sys.version.split()[0],np.__version__,os.nice(0))
    rnd=np.random.default_rng(5151)
    Y=rnd.normal(size=(N,5))
    for label,S in cyclic():
        mode,r=residual(S)
        if r is None:print(label,mode);continue
        K,roots=r
        X,M,good=roots(Y)
        best=M.max(axis=1)
        real=(M>-1.e9).sum(axis=1)
        print(label,'miss real',int((real==0).sum()),'miss domain',int((best<-1).sum()),'bad',int((~good).sum()),
            'worst',round(float(best.min()),6),'roots',sorted(Counter(map(int,real)).items()))
if __name__=='__main__':demo(int(sys.argv[1]))
