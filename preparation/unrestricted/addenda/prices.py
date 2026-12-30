"""Exact transition prices and realizing machines for a finite set of rational profiles.

Run from the root of preparation/. See the README for the input format.
The price theorem refers to the prescribed branches of affine191 only.
All terminal indices are common across the input points.
"""
from pathlib import Path
from fractions import Fraction as F
from contextlib import redirect_stdout
from itertools import product, combinations
import argparse, json, runpy, sys

if not __debug__:
    raise SystemExit('enable assertions')
home=Path(__file__).resolve().parent
with redirect_stdout(sys.stderr):
    data=runpy.run_path(str(home.parent/'route-review/subsets/construct.py'))
(I,C,X,M,Q,R,E,Y,pts,doc,m,tau,add,scale,delta,mass,expand,proj,match_basis,
 init,pack_M,center_Q,leaf_Q,compressed,variation)=(
 data[s] for s in ('I C X M Q R E Y pts doc m tau add scale delta mass expand proj '
                   'match_basis init pack_M center_Q leaf_Q compressed variation').split())
zero=F(0)
indices={v:k for k,v in enumerate(Y)}

def number(x):
    if type(x) not in (int,str):
        raise ValueError('coordinates must be integers or rational strings')
    return F(x)

def vector(v):
    if type(v)!=list or len(v)!=4:
        raise ValueError('exactly four coordinates are required')
    v=tuple(map(number,v))
    if min(v)<0 or sum(v)!=1:
        raise ValueError('expected nonnegative coordinates of sum one')
    return v

def profiles(raw):
    if type(raw)!=list or not raw or any(type(z)!=list or len(z)!=2 for z in raw):
        raise ValueError('expected a nonempty array of [p,q] pairs')
    return [(vector(p),vector(q)) for p,q in raw]

def table(p,q):
    h=p.index(1)+1 if max(p)==1 else None
    if h and max(q)==1:
        return h,pts[h,q.index(1)+1]
    result=({},{},{})
    for i,x in zip(I,p):
        for j,y in zip(I,q):
            if not x*y:continue
            for dst,src in zip(result,pts[i,j],strict=True):
                for key,v in src.items():
                    add(dst.setdefault(key,{}),v,x*y)
    assert expand(*result[:2])==result[2]
    return h,result

def centers(rows):
    cset=set(h for h,_ in rows)
    d={i for i in I if any(b[X[i]]!=rows[0][1][2][X[i]] for h,(_,_,b) in rows)}
    return cset,d

def problem(rows):
    """Return all data used in the formula. None for b means width 190 is impossible."""
    H,d=centers(rows)
    ans=dict(d=d,N0=191+len(d),b=None,H=H)
    if None in H:
        return ans
    c={(i,j):min(m(b,i,j) for _,(_,_,b) in rows) for i in I for j in E[i]}
    if len(H)>1:
        J=H-{1}
        forced={i for i in I if any(h in J and i!=h and m(b,i,h)>c[i,h] for h,(_,_,b) in rows)}
        if 1 in H: forced.add(1)
        return ans|dict(c=c,J=J,forced=forced,b=len(d)+len(J)+len(forced))
    h,=H
    active={j for j in I if j!=h and any(m(b,j,h)>c[j,h] for _,(_,_,b) in rows)}
    k=len(active)
    assert k in (0,2,3)
    ans.update(h=h,k=k,active=active)
    if not k or (h==1 and k==2): ans['N0']-=1
    ans['b']=len(d)+(int(k>0) if h==1 else k)
    if h==1 or k!=2:
        return ans
    l,=set(I)-{h}-active
    a,t=sorted(active)
    if (h,l)==(3,4): a,t=2,1
    alpha=c[l,a]
    band=[(m(b,l,a)-alpha-m(b,a,t),m(b,l,a)-alpha) for _,(_,_,b) in rows]
    W=max(y for _,y in band)
    D=max([zero]+[low for low,_ in band])
    triple=any(0<low and y<D for low,y in band)
    assert 0<=D<=W
    ans['b']+=int(triple)
    return ans|dict(l=l,a=a,t=t,alpha=alpha,W=W,D=D,band=band,triple=triple)

def width(s,r):
    assert isinstance(r,int) and r>=0
    return 190 if s['b'] is not None and r>=s['b'] else max(191,s['N0']-r)

def price(s):
    out={k:s[k] for k in ('N0','b','k','l','a','t','triple') if k in s}
    out['d']=len(s['d'])
    out['costs']=[width(s,r) for r in range((s['b'] if s['b'] is not None else len(s['d']))+1)]
    if 'band' in s:
        out.update(W=str(s['W']),D=str(s['D']),alpha=str(s['alpha']),
                   intervals=[[str(low+s['alpha']),str(high+s['alpha'])] for low,high in s['band']])
    if 'J' in s:
        out.update(J=sorted(s['J']),forced=sorted(s['forced']))
    return out

def mixed(h,T,L,B,s):
    t,l=init(T,L,B)
    J,c,bad=s['J'],s['c'],s['forced']
    j0=min(J)
    mid={i:('M',i) for i in I[1:]}
    if h!=1: mid[1]=('D',j0)
    packed={}
    for i,idx in mid.items():
        w={} if i in bad else {j:m(B,i,j)-c[i,j] for j in E[i]}
        if h!=1 and i!=h: assert not w.get(h)
        packed[i]=pack_M(t,l,B,i,idx,w)
    for i in I[1:]:
        if i!=h:leaf_Q(t,l,B,i,h,('D',h if h!=1 and i==j0 else i))
    if h==1:
        t[M[1]]={('D',i):F(4,123) for i in I[1:]}
        t[M[1]].update(match_basis(delta(B[M[1]],proj(B[M[1]])),l))
    else:
        del packed[h]
        center_Q(t,l,B,h,packed,mid)
    return t,l

def anchored(T,L,B,s,short):
    """The center is 1. In the two-edge case an extra normalized
    pure label eliminates the changing X_1 transition at width 191."""
    t,l=compressed(1,T,L,B)
    if short:return t,l
    assert s['k']==2
    active=s['active']
    u,=set(I)-{1}-active
    t={a:w.copy() for a,w in t.items()}
    l=l.copy()
    extra={E[1][j]:m(B,1,j)/123 for j in active if m(B,1,j)}
    v={E[1][j]:B[X[1]][E[1][j]] for j in active if E[1][j] in B[X[1]]}
    key=('share',1,u)
    new=add(scale(l[key],F(4,123)),extra)
    w=mass(new)
    l[key]=scale(new,1/w)
    t[M[1]][key]=w
    t[Q[u]][key]=tau*w
    l['new']=scale(v,1/mass(v))
    for branch,part in ((M[1],extra),(Q[u],add(scale(extra,tau),v,F(1,4))),(X[1],v)):
        for idx,r in match_basis(part,l).items():
            t[branch][idx]-=r
            if not t[branch][idx]:del t[branch][idx]
    t[Q[u]]['new']=mass(v)/4
    t[X[1]]['new']=mass(v)
    return t,l

def single(h,T,L,B,s,alternative=None):
    """h != 1. 'alternative' is for testing the two limits at a common cut."""
    t,l=init(T,L,B)
    for i in I[1:]:
        if i!=h:leaf_Q(t,l,B,i,h,('D',i))
    mid={i:('M',i) for i in I}
    leaves=set(I)-{h}
    pack_M(t,l,B,h,mid[h],{j:m(B,h,j) for j in leaves})
    v={j:{} for j in leaves}
    if s['k']==0:
        v={i:{j:m(B,i,j) for j in leaves-{i}} for i in leaves}
    elif s['k']==2 and not s['triple']:
        u,a,b,W,D=(s[k] for k in ('l','a','t','W','D'))
        y=m(B,u,a)-s['alpha']
        weight=max(W,2*D)
        take=y>=D if alternative is None else alternative
        z=D if take else 0
        assert 0<=z<=D and 0<=y-z<=m(B,a,b)
        assert 0<=weight-D-y+z<=m(B,b,a)
        v[u]={a:y,b:W-y}
        v[a]={u:weight-y,b:y-z}
        v[b]={u:y,a:weight-D-y+z}
        if z:mid[a],mid[b]=mid[b],mid[a]
    packed={i:pack_M(t,l,B,i,mid[i],v[i]) for i in leaves}
    center_Q(t,l,B,h,packed,mid)
    return t,l

def lift(t,l,B,indices):
    """Erase the dependence of selected X rows by dedicated labels."""
    t=t.copy()
    l=l.copy()
    for i in indices:
        branch=X[i]
        w=mass(B[branch])
        key=('X',i)
        l[key]=scale(B[branch],1/w)
        t[branch]={key:w}
    return t,l

def implement(rows,s,r):
    n=width(s,r)
    base=190 if s['N0']==190+len(s['d']) else 191
    result=[]
    for h,(T,L,B) in rows:
        fix=()
        if n==190 and len(s['H'])>1:
            t,l=mixed(h,T,L,B,s)
        elif n==190 or base==190:
            if h==1:
                t,l=anchored(T,L,B,s,n==190 or s['k']==0)
            else:
                t,l=single(h,T,L,B,s)
            # At h=1,k=2 the first increase in width stabilizes both X_1 and M_1.
            available=s['d']-{1} if h==1 and s['k']==2 else s['d']
            assert 0<=n-len(l)<=len(available)
            fix=sorted(available)[:n-len(l)]
        else:
            t,l=T,L
            fix=sorted(s['d'])[:n-191]
        t,l=lift(t,l,B,fix)
        assert len(l)==n and all(mass(z)==1 for z in l.values())
        assert all(w and min(w.values())>0 for w in t.values())
        assert set(l)==set().union(*t.values())
        assert expand(t,l)==B
        assert not result or set(l)==set(result[0][1])
        result.append((t,l))
    change=variation([t for t,l in result])
    assert len(change)<=r
    if n==190:assert len(change)==s['b'], (len(change),s['b'])
    return result,sorted(change)

def serialize(t,l):
    """The public challenge format carries the skip and read laws.
    Recover all prepared and residual parts after serializing."""
    order=sorted(l,key=lambda x:(not isinstance(x,int),x if type(x)==int else repr(x)))
    pos={key:str(j) for j,key in enumerate(order)}
    first,mid,_=doc['layers']
    def send(s,c):
        return {pos[i]:str(v) for i,v in t.get((s,c),{}).items()}
    middle=[row|dict(next_skip=send(s,-1),next_read=[send(s,c) for c in C])
            for s,row in enumerate(mid)]
    last=[]
    check={}
    for i in order:
        skip={}
        read=[{} for _ in C]
        decoded={}
        for (c,v),w in l[i].items():
            if c==-1:
                k=indices[v]
                skip[str(k)]=str(w)
                decoded[-1,k]=w
            else:
                for a in (C if c==-2 else (c,)):
                    k=indices[''.join(sorted(v+str(a)))]
                    decoded[a,k]=decoded.get((a,k),zero)+w
                    read[a][str(k)]=str(decoded[a,k])
        last.append(dict(skip=skip,read=read))
        check[i]=decoded
    assert data['decode_labels'](check)==l
    return json.dumps(dict(k=5,layers=[first,middle,last]),sort_keys=True,separators=(',',':')).encode()+b'\n'

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('file',type=Path,help='JSON array of [p,q] pairs')
    parser.add_argument('--r',type=int,default=0,help='number of transitions that may vary')
    parser.add_argument('--emit',type=int,help='write only the verified machine at this zero-based position')
    opt=parser.parse_args()
    if opt.r<0:parser.error('expected nonnegative r')
    try:
        cases=profiles(json.loads(opt.file.read_bytes()))
    except (ValueError,TypeError,ZeroDivisionError,OSError) as exc:parser.error(str(exc))
    if opt.emit is not None and not 0<=opt.emit<len(cases):
        parser.error('position outside the parameter set')
    rows=[table(p,q) for p,q in cases]
    s=problem(rows)
    machines,change=implement(rows,s,opt.r)
    out=price(s)|dict(r=opt.r,width=width(s,opt.r),varying=change,points=len(cases))
    if opt.emit is None:
        print(json.dumps(out,sort_keys=True))
    else:
        print(json.dumps(out,sort_keys=True),file=sys.stderr)
        i=opt.emit
        blob=serialize(*machines[i])
        with redirect_stdout(sys.stderr):
            checker=runpy.run_path(str(home.parent/'test_family.py'))
            checker['section']['verify'](blob,*cases[i],width(s,opt.r))
        sys.stdout.buffer.write(blob)

if __name__=='__main__':main()
