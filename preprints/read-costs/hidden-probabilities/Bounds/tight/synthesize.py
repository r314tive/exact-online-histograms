"""Reconstruct integral separating tests from a short list of pivot positions.
Neither the pivot selection nor this arithmetic is trusted by the Lean proof.
"""
from pathlib import Path
from math import comb, gcd, prod
import sys, hashlib
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root))
import matrix

CHECKSUM={
 14:'0b2488108607a072d6897510b1d488068f5f8adcb4d27de7e1123c90b257ca95',
 15:'70b266b0db22ebab13de742755632380e111e5012d88b126b12d305079ba8b4b'
}

def cells(q,xs,D):
    kind,a,j,v=q
    total=sum(v)
    for x in xs:
        n=sum(x)+j
        if n>D:
            yield 0
            continue
        k=min(5,n)
        if kind=='h':
            if total!=k:
                yield 0
                continue
            num=prod(comb(c+(j if i==a else 0),d) for i,(c,d) in enumerate(zip(x,v)))
        else:
            assert kind=='s' and total==j-1
            w=sorted(c+d for c,d in zip(x,v))
            num=prod(w[:4])*(w[4]+1)
        den=comb(n,k)
        assert 0<=num<=den and 72072%den==0
        yield num*(72072//den)

def build(D):
    histories,tests=matrix.data(D)
    pairs=[tuple(map(int,s.split())) for s in (root/f'pivots{D}.txt').read_text().splitlines()]
    n={14:1065,15:1210}[D]
    keys=sorted({j for i,j in pairs})
    assert len(pairs)==len(keys)==n
    assert [i for i,j in pairs]==sorted({i for i,j in pairs})
    xs=[histories[i] for i,j in pairs]
    # The last n entries of a column are its coefficients in the elementary
    # test basis. Every leading entry is an integral combination of these.
    cols={}
    for k,j in enumerate(keys):
        v=list(cells(tests[j],xs,D))+[0]*n
        v[n+k]=1
        cols[j]=v
    for r,(i,j) in enumerate(pairs):
        p=cols.pop(j)
        assert p[r] and not any(p[:r])
        terms=[(k,w) for k,w in zip(keys,p[n:]) if w]
        b=max(abs(w).bit_length() for k,w in terms)
        yield f'{i} {j} {b}'+''.join(f' {k}:{w:x}' for k,w in terms)+'\n'
        # Primitive fraction-free elimination. Later pivots fit this row.
        # Removing previously solved rows only saves work on zeros.
        u=p[r+1:]
        t=sum(xs[r])
        for k,c in cols.items():
            if not c[r]:continue
            assert k>j and t+tests[k][2]<=D
            g=gcd(p[r],c[r])
            a,b=p[r]//g,c[r]//g
            w=[a*x-b*y for x,y in zip(c[r+1:],u)]
            d=gcd(*w[-n:])
            if d!=1:w=[v//d for v in w]
            c[r:]=[0]+w
        if (r+1)%100==0:print('eliminated',D,r+1,n,flush=True)

def records(D):
    raw=''.join(build(D)).encode('ascii')
    got=hashlib.sha256(raw).hexdigest()
    if got!=CHECKSUM[D]:raise ValueError(f'coefficient checksum mismatch {D} {got}')
    print('PASS regenerated coefficients',D,len(raw),got,flush=True)
    return raw

if __name__=='__main__':
    for s in sys.argv[1:]:records(int(s))
