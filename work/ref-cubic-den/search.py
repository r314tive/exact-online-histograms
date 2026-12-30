"""Search only. Integer proof is separately replayed by verify.py."""
import sys,zlib,struct
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from chart import *
def solve3(oracle,hint=None):
    V=[((1<<i | 4<<j | 16<<k),(i*2,j*10,k*2)) for i in [0,1] for j in [0,1] for k in [0,1]]
    for l in range(70):
        if l==0 and hint:x=hint
        elif l==0:x=(.164,1.4,.284)
        else:x=tuple(sum(y)/len(V) for y in zip(*(p for mask,p in V)))
        u,r=oracle(x)
        if u< -1e-8:return x,l
        A,m,v,c=r
        good=[];bad=[]
        for mask,p in V:
            h=A*p[0]+m*p[1]+v*p[2]+c+2e-8
            (good if h<=0 else bad).append((mask,p,h))
        if not good:return None,l
        V=[(mask,p) for mask,p,h in good]
        for mask,p,h in good:
            for mask2,q,h2 in bad:
                if (mask&mask2).bit_count()<2:continue
                a=h/(h-h2)
                if a<1.e-13:continue
                V.append(((mask&mask2)|(64<<l),tuple(y+(z-y)*a for y,z in zip(p,q))))
    return None,70
def search(data,box):
    C,F,G,gap=data
    p0,p1,q0,q1=box
    subsample=lambda rows,l,h:[rows[l+(h-l)*i//12] for i in range(13)]
    F0=subsample(F,p0,q1)
    G0=subsample(G,q0,J)
    def oracle(w):
        A,m,v=w
        def f(r):return A*r[0]+m*r[1]+v*r[2]+r[3]
        def probe(h,k):
            L=[max(C,key=f),G[J],k,h];counts=[1,1,3,44 if f(h)>0 else 29]
            row=[sum(k*t for k,t in zip(col,counts)) for col in zip(*L)]
            row[3]+=gap[p1]
            return f(row)/R,tuple(y/R for y in row)
        u,row=probe(max(F0,key=f),max(G0,key=f))
        if u< -1e-8:
            h=max((F[i] for i in range(p0,q1+1)),key=f)
            k=max((G[i] for i in range(q0,J+1)),key=f)
            F0.append(h);G0.append(k)
            return probe(h,k)
        return u,row
    x,k=solve3(oracle)
    if not x:return None
    w=tuple(round(max(e,0)*R) for e in x)
    return w if upper(data,box,w)<0 else None
def prove():
    cipher=bytearray()
    for lo,hi in ranges():
        data=chart(lo,hi)
        todo=[(PLO,PHI,0,J)]
        count=0
        while todo:
            box=todo.pop()
            if box[0]>box[3]:continue
            w=search(data,box)
            if w:
                count+=1;cipher.extend(b'W'+struct.pack('>3Q',*w))
            else:
                try:todo.extend(children(box))
                except AssertionError:
                    print('not proved',lo,hi,box,flush=True)
                    raise
                cipher.extend(b'S')
        print(lo,hi,count,flush=True)
    (here/'weights.z').write_bytes(zlib.compress(cipher,9))
if __name__=='__main__':prove()
