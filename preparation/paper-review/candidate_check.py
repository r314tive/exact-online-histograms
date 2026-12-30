"""Independent exact check of candidate181, plus two constructive tests.

Run with Python 3.11+ and assertions enabled. Uses only JSON and the standard
library. No solver, generator imports, temporary files, or network access.
"""
from collections import Counter, defaultdict
from copy import deepcopy
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import product,combinations
from math import comb,lcm
from pathlib import Path
import json,platform,re

if not __debug__: raise SystemExit('enable assertions')
A='01234'
digits=range(5)
sort=lambda w: ''.join(sorted(w))
mult=Counter(sort(p) for p in product(A,repeat=5))
out=sorted(mult)
idx={w:str(i) for i,w in enumerate(out)}
U=lambda i:A.replace(i,'')
h=lambda i,j:sort(U(i)+j)
E=lambda i,j,t:sort(U(i).replace(t,'')+j)
S='s'

def unique(items):
    assert len(items)==len(dict(items))
    return dict(items)

def measure(m,N):
    assert type(m)==dict
    for s,w in m.items():
        assert str(int(s))==s and 0<=int(s)<N
        assert type(w)==str and re.fullmatch('[1-9][0-9]*(/[1-9][0-9]*)?',w)
    return {int(s):Q(w) for s,w in m.items()}

def stop(row):
    # ('s',y) is a skip answer. (c,v) is the old part on reading c.
    mass={(S,out[i]):p for i,p in measure(row['skip'],126).items()}
    assert len(row['read'])==5
    for c,r in zip(A,row['read']):
        for i,p in measure(r,126).items():
            assert c in out[i]
            mass[c,out[i].replace(c,'',1)]=p
    return mass

def prepared(m):
    return sum(min(m.get((c,v),0) for c in A) for a,v in m if a=='0')

def total(m):
    d=[sum(v for (k,_),v in m.items() if k in (S,c)) for c in A]
    assert len(set(d))==1 and d[0]>0 and min(m.values())>=0
    return d[0]

def mix(weights,rows):
    result={}
    for i,p in weights.items():
        for k,r in rows[i].items():
            result[k]=result.get(k,0)+p*r
    return result

def trans(row,c):
    return Counter({int(s):Q(p) for s,p in row['next_skip'].items()})+Counter({
        int(s):Q(p) for s,p in row['next_read'][int(c)].items()})

@cache
def target(w):
    # Enumerate sets of positions by omitting 1, 2 or 3 labelled occurrences.
    count=[]
    for c in A:
        text=w+c
        count.append(Counter(sort(a for k,a in enumerate(text) if k not in omitted)
                      for omitted in combinations(range(len(text)),len(text)-5)))
    skip=count[0].copy()
    for r in count[1:]: skip &= r
    joint={(S,y):p for y,p in skip.items()}
    for c,r in zip(A,count):
        for y,p in (r-skip).items():
            assert c in y
            joint[c,y.replace(c,'',1)]=p
    den=comb(len(w)+1,5)
    assert total(joint)==den
    return joint,den,Q(prepared(joint),den)

def parse(layer,nxt):
    rows=[];edges={c:[] for c in A};D=1
    for r in layer:
        assert set(r)==({'skip','read'}|({'next_skip','next_read'} if nxt else set()))
        m=stop(r)
        assert total(m)==1
        D=lcm(D,*(v.denominator for v in m.values()))
        rows.append(m)
        if nxt:
            s=measure(r['next_skip'],nxt)
            assert sum(s.values())==sum(v for (k,y),v in m.items() if k==S)
            assert len(r['next_read'])==5
            for c,dist in zip(A,r['next_read']):
                d=measure(dist,nxt)
                assert sum(d.values())+sum(s.values())==1
                D=lcm(D,*(v.denominator for v in [*s.values(),*d.values()]))
                edges[c].append(Counter(s)+Counter(d))
    def scale(m):return {k:v.numerator*(D//v.denominator) for k,v in m.items()}
    return D,list(map(scale,rows)),{c:list(map(scale,a)) for c,a in edges.items()}

def check(doc):
    assert set(doc)=={'k','layers'} and doc['k']==5
    layers=doc['layers']; widths=tuple(map(len,layers))
    assert len(widths)==3 and widths[:2]==(126,181)
    state={h:{i:1} for i,h in enumerate(out)}
    losses=[];den=1;seen=0
    for t,layer in enumerate(layers):
        D,rows,edges=parse(layer,widths[t+1] if t<2 else 0)
        assert set().union(*state.values())==set(range(len(layer)))
        den*=D
        ready=list(map(prepared,rows))
        next_state={};gaps={}
        for word,mapping in state.items():
            ref,F,best=target(sort(word))
            actual=mix(mapping,rows)
            assert ref.keys()==actual.keys() and all(v*F==ref[k]*den for k,v in actual.items()),word
            gaps[word]=best-Q(sum(n*ready[i] for i,n in mapping.items()),den)
            assert gaps[word]>=0
            seen+=5
            if t<2:
                for c in A:
                    nxt=mix(mapping,edges[c])
                    assert sum(nxt.values())==den
                    next_state[word+c]=nxt
        state=next_state;losses.append(gaps)
    assert seen==19530 and list(map(len,losses))==[126,630,3150]
    assert not any(losses[0].values())
    return losses

def kind(w):
    if len(set(w[:6]))==5:return 'A' if w[:5]==A else 'B'
    return ''.join(map(str,sorted(Counter(w[:6]).values(),reverse=True)))

def L(w):
    return Q((1+(w[:5]==A))*(sort(w[:6])==sort(A+w[6])),63)

def describe(name,doc,loss):
    serialized=(json.dumps(doc,sort_keys=True,separators=(',',':'))+chr(10)).encode('ascii')
    print(name,tuple(map(len,doc['layers'])),'sha256',sha256(serialized).hexdigest())
    hist=[Counter() for _ in range(3)]
    for w,d in loss[2].items():
        n=mult[w[:5]]*5
        a=loss[1][w[:6]]
        assert d>=L(w)
        for H,x in zip(hist,(a,d,a+d)): H[x]+=n
    means=[]
    for tag,H in zip(('middle','final','sum'),hist):
        assert sum(H.values())==5**8
        m=sum(d*n for d,n in H.items())/5**8
        print(' ',tag,'mean',m,'max',max(H),'counts',{str(k):v for k,v in sorted(H.items())})
        means.append(m)
    return means

def identify(doc):
    # Recover the labels directly from the first transition distributions.
    first=doc['layers'][0]
    labels={}
    def by_weight(p,w):
        k,=[i for i,v in p.items() if v==w]
        return k
    for j in A:
        for i in U(j):
            top=first[int(idx[h(i,j)])]
            skip=measure(top['next_skip'],181)
            a=labels['A',i,j]=by_weight(skip,Q(55,336))
            x=labels.setdefault(('X',i),by_weight(skip,Q(1,336)))
            assert skip=={a:Q(55,336),x:Q(1,336)}
            v=labels['V',i,j]=by_weight(trans(top,j),Q(31,168))
            c=labels.setdefault(('C',j),by_weight(trans(top,i),Q(1,3)))
    for j in A:
        B={labels['C',j]:Q(1,3)}
        for i in U(j):
            B[labels['A',i,j]]=Q(55,336)
            B[labels['X',i]]=Q(1,336)
        for i in U(j):
            top=first[int(idx[h(i,j)])]
            assert trans(top,i)==B
            for b in A:
                weights=trans(top,b)
                assert weights[labels['A',i,j]]>0 and weights[labels['X',i]]>0
                if b!=i:
                    n=3 if b==j else 2
                    assert weights[labels['A',i,j]]==Q(55*n,672)
                    assert weights[labels['V',i,j]]==Q(124*n,2016)
    # At a triple T(i,j) the three additional X states have mass
    # 15/672 each. Each occurs at three different triples with fixed i.
    # Their intersecting supports force a pure old U_i at a middle read.
    allx=set()
    for i in A:
        hit=Counter()
        for j in U(i):
            top=first[int(idx[h(i,j)])]
            law=trans(top,j)
            assert law[labels['X',i]]==Q(1,336)
            extra={s for s,p in law.items() if p==Q(15,672)}
            assert len(extra)==3
            hit.update(extra)
        assert len(hit)==4 and set(hit.values())=={3}
        allx.update(hit)
    assert len(allx)==20 and allx.isdisjoint(labels.values())
    assert len(set(labels.values()))==len(labels)==50
    # All starts with a non-full six-letter histogram give the same law.
    same={}
    for history,r in zip(out,first):
        for a in A:
            z=sort(history+a)
            if len(set(z))<5:
                assert same.setdefault(z,trans(r,a))==trans(r,a)
    # Verify all 20 triple and 30 double histogram decompositions used in
    # the oscillation bound, including the coefficients of both A states.
    for i in A:
        for j in U(i):
            z=sort(h(i,j)+j)
            w=same[z]
            assert w[labels['A',i,j]]*336==Q(165,2)
            for k in U(i).replace(j,''):
                z=sort(h(i,j)+k)
                w=same[z]
                assert w[labels['A',i,j]]*336==w[labels['A',i,k]]*336==55
    return labels

def put_stop(row,m):
    n=total(m)
    row['skip']={idx[y]:str(v/n) for (a,y),v in m.items() if a==S and v}
    row['read']=[{idx[sort(y+c)]:str(v/n) for (a,y),v in m.items() if a==c and v} for c in A]

def cycle(doc,labels,missing='1'):
    # For every doubled j and b outside {missing,j}, send 1/9 around
    # each oriented triangle missing -> b -> t -> missing. At each vertex
    # the E-sum is unchanged. Cancel against the partner V in other prefixes.
    alt=deepcopy(doc)
    for j in U(missing):
        for b in U(missing).replace(j,''):
            for t in U(missing).replace(j,'').replace(b,''):
                triangle=missing+b+t
                for m,i in enumerate(triangle):
                    to,fr=triangle[(m+1)%3],triangle[m-1]
                    for tag,w in [('A',Q(1,55)),('V',-Q(3,124))]:
                        row=alt['layers'][1][labels[tag,i,j]]
                        masses=stop(row)
                        masses[b,E(i,j,to)]+=w/9
                        masses[b,E(i,j,fr)]-=w/9
                        put_stop(row,masses)
    return alt

def relax(doc,labels):
    """Allow a new final layer. Keep the entire first layer fixed.

    Transition pairs of A and V are weighted in the ratio 55 : 124/3.
    Modify their conditional laws in opposite directions and offset the
    remaining changes in each full B class through C. Then split each
    incoming decision into common skip and letter-dependent read.
    """
    alt=deepcopy(doc)
    _,middle,last=alt['layers']
    old=list(map(stop,last))
    lookup={json.dumps(r,sort_keys=True):str(i) for i,r in enumerate(last)}
    def emit(m):
        # Normalize a whole final stopping law as one new state.
        row={}
        put_stop(row,m)
        key=json.dumps(row,sort_keys=True)
        if key not in lookup:
            lookup[key]=str(len(last));last.append(row)
        return str(lookup[key])
    for j in A:
        states={('C',j):Q(112)}
        for i in U(j):
            states['A',i,j]=Q(55)
            states['V',i,j]=Q(124,3)
        dest={};shared={}
        for key,n in states.items():
            row=middle[labels[key]]
            for b in A:
                dst=mix(trans(row,b),old)
                dest[key,b]=defaultdict(Q,{k:n*v for k,v in dst.items()})
            raw=mix(measure(row['next_skip'],len(old)),old)
            shared[key]=defaultdict(Q,{k:n*v for k,v in raw.items()})
        for i in U(j):
            a,v=('A',i,j),('V',i,j)
            for t in U(j).replace(i,''):
                other=('A',t,j),('V',t,j)
                k=next(x for x in A if x not in (i,j,t))
                e=E(i,j,t)
                def shift(key,c,y,z,amount=Q(1,3)):
                    dest[key,i][c,y]+=amount
                    dest[key,i][c,z]-=amount
                # Incoming b=i. Each move conserves every decision total.
                shift(a,i,e,U(t));shift(v,i,U(t),e)
                shift(other[0],i,U(t),e);shift(other[1],i,e,U(t))
                shift(a,t,U(k),e);shift(v,t,e,U(k))
                shift(other[0],t,e,U(t));shift(other[1],t,U(t),e)
                shift(('C',j),t,U(t),U(k))
        for key,n in states.items():
            row=middle[labels[key]]
            tag=key[0]
            m=defaultdict(Q)
            if tag=='C':
                m[S,A]=Q(48)
                for c in A:
                    for g in U(c):m[c,U(g)]=Q(16)
                common={k:x*Q(48,52) for k,x in shared[key].items()}
            else:
                i=key[1]
                m[S,h(i,j)]=Q(16)
                common=defaultdict(Q)
                for c in A:
                    m[c,U(i)]=Q(15) if tag=='A' else Q(4,3)
                    for t in U(j).replace(i,''):
                        e=E(i,j,t)
                        m[c,e]=Q(8)
                        if tag=='A':common[c,e]=3+Q((c==i)-(c==t),3)
                        else:shared[key][c,e]-=Q(1,3)
                if tag=='V':common=shared[key]
                else:
                    common[S,h(i,j)]=Q(6)
                    for c in A:common[c,U(i)]=sum(x for (a,_),x in m.items() if a==S)-6-sum(x for (a,_),x in common.items() if a==c)
            assert total(m)==n
            skip=total(common)
            assert skip==(48 if tag=='C' else 16)
            put_stop(row,m)
            row['next_skip']={emit(common):str(skip/n)}
            row['next_read']=[]
            for b in A:
                residual=dest[key,b].copy()
                for k,x in common.items():residual[k]-=x
                assert min(residual.values())>=0,(key,b,min(residual.items(),key=lambda z:z[1]))
                assert total(residual)==n-skip
                row['next_read'].append({emit(residual):str((n-skip)/n)})
    # Renumber only positive-reach states.
    used=set()
    for row in middle:
        for m in [row['next_skip'],*row['next_read']]:used.update(m)
    index={k:str(i) for i,k in enumerate(sorted(used,key=int))}
    last[:]=[last[int(k)] for k in index]
    for row in middle:
        row['next_skip']={index[k]:v for k,v in row['next_skip'].items()}
        row['next_read']=[{index[k]:v for k,v in m.items()} for m in row['next_read']]
    return alt

def narrow(doc,labels,j='0',pair='12',x=Q(2,9)):
    """Move a single E edge instead of the full family. Add ten last rows.
    The second loss decreases for B_j and several one-hole prefixes. The
    final envelope is sacrificed, but maximum width remains 181.
    """
    alt=deepcopy(doc)
    _,middle,last=alt['layers']
    old=list(map(stop,last))
    def emit(m):
        r={}
        put_stop(r,m)
        last.append(r)
        return len(last)-1
    def encoded(row,N):
        assert min(row.values())>=0
        return {str(k):str(v/N) for k,v in row.items() if v}
    def raw(row,N):
        return defaultdict(Q,{int(k):Q(v)*N for k,v in row.items()})
    def terminal(rd,delta,N):
        m=defaultdict(Q,mix(rd,old))
        for key,d in delta.items():m[key]+=d
        assert min(m.values())>=0
        return {str(emit(m)):str(total(m)/N)}
    c_row=middle[labels['C',j]]
    cm=defaultdict(Q,{k:v*112 for k,v in stop(c_row).items()})
    ck=raw(c_row['next_skip'],112)
    su=old.index({(S,A):Q(1)})
    ck[su]-=2*x
    c_row['next_skip']=encoded(ck,112)
    for b in A:
        rd=raw(c_row['next_read'][int(b)],112)
        rd[su]+=2*x
        c_row['next_read'][int(b)]=encoded(rd,112)
    for i,t in (pair,pair[::-1]):
        k=next(a for a in A if a not in (i,j,t))
        e=E(i,j,t);u=U(i)
        pe=old.index({(c,e):Q(1) for c in A})
        pu=old.index({(c,u):Q(1) for c in A})
        z={};bar={}
        for c in A:
            f=Q(1+(c==i)-(c==t),2)
            z[c,e]=bar[c,u]=f
            z[c,u]=bar[c,e]=1-f
        zi,bi=emit(z),emit(bar)
        cm[S,h(i,j)]-=x
        for b in A:cm[b,u]+=x*(1-(b==i)+(b==t))
        rd=raw(c_row['next_read'][int(i)],112)
        c_row['next_read'][int(i)]=terminal(rd,{(t,U(t)):x,(t,U(k)):-x},112)
        for tag,N,sign in [('A',Q(55),1),('V',Q(124,3),-1)]:
            row=middle[labels[tag,i,j]]
            sm=defaultdict(Q,{k:v*N for k,v in stop(row).items()})
            sm[S,h(i,j)]+=sign*x
            for b in A:
                sm[b,e]+=sign*x*((b==t)-(b==i))
                sm[b,u]-=sign*x*(1-(b==i)+(b==t))
            put_stop(row,sm)
            shared=raw(row['next_skip'],N)
            shared[pe]-=x
            if tag=='A':shared[zi]+=2*x
            row['next_skip']=encoded(shared,N)
            for b in A:
                rd=raw(row['next_read'][int(b)],N)
                if b==i:
                    delta=defaultdict(Q,{(i,e):sign*x,(i,U(t)):-sign*x,
                                          (t,e):-sign*x,(t,U(k)):sign*x})
                    for c in A:
                        delta[c,e]+=x
                        if tag=='A':
                            delta[c,e]-=2*x*z[c,e]
                            delta[c,u]-=2*x*z[c,u]
                    row['next_read'][int(b)]=terminal(rd,delta,N)
                    continue
                if b==t:
                    rd[pu]-=x
                    if tag=='V':rd[bi]+=2*x
                elif tag=='V':rd[pe]+=x
                else:
                    rd[pe]-=x;rd[pu]-=2*x;rd[bi]+=2*x
                row['next_read'][int(b)]=encoded(rd,N)
    put_stop(c_row,cm)
    return alt

def main():
    print(platform.system(),platform.machine(),platform.python_version())
    root=Path(__file__).resolve().parents[1]/'constrained'
    raw=(root/'candidate181.json').read_bytes()
    assert sha256(raw).hexdigest()=='d807fa14d78e24ec05e810cb743a9c87e3f005c87f304114abc1176f09274475'
    doc=json.loads(raw,object_pairs_hook=unique)
    labels=identify(doc)
    result=check(doc)
    means=describe('candidate',doc,result)
    assert means==[Q(44,4375),Q(32,65625),Q(692,65625)]
    for w,x in result[1].items():
        assert x=={'B':Q(1,84),'3111':Q(5,336),'2211':Q(5,252)}.get(kind(w),0)
    assert all(x==L(w) for w,x in result[2].items())
    assert max(result[1][w[:6]]+x for w,x in result[2].items())==Q(2,63)
    alt=cycle(doc,labels)
    assert alt['layers'][0]==doc['layers'][0] and alt['layers'][2]==doc['layers'][2]
    for x,y in zip(doc['layers'][1],alt['layers'][1]):
        assert all(x[tag]==y[tag] for tag in ('next_read','next_skip','skip'))
    changes=check(alt)
    assert describe('flow cycle',alt,changes)==means
    assert result[2]==changes[2]
    for w,x in changes[1].items():
        if kind(w) in ('3111','2211'):
            smallest={'3111':Q(1,84),'2211':Q(1,63)}[kind(w)]
            assert x>=smallest and (x==smallest)==('1' not in w)
        else:
            assert x==result[1][w]
    diffs=Counter()
    for w,x in result[1].items():
        if x!=changes[1][w]:diffs[kind(w),changes[1][w]-x]+=mult[w[:5]]*25
    print('  changed counts',dict(diffs))
    for k in ('3111','2211'):
        for sign in (-1,1):
            w=next(w for w,x in result[1].items() if kind(w)==k and sign*(changes[1][w]-x)>0)
            print(' ',w,result[1][w],'->',changes[1][w])
    for missing in '0234':
        extra=cycle(doc,labels,missing)
        trial=check(extra)
        assert trial[2]==result[2]
        for w,x in trial[1].items():
            if kind(w) in ('3111','2211'):
                smallest={'3111':Q(1,84),'2211':Q(1,63)}[kind(w)]
                assert x>=smallest and (x==smallest)==(missing not in w)
            else:
                assert x==result[1][w]
    small=narrow(doc,labels)
    assert small['layers'][0]==doc['layers'][0] and len(small['layers'][2])==181
    sr=check(small)
    assert describe('one edge',small,sr)==[Q(388,39375),Q(752,984375),Q(3484,328125)]
    assert max(sr[1][w[:6]]+x for w,x in sr[2].items())==max(sr[2].values())==Q(2,63)
    assert sum(25*mult[w[:5]] for w,x in sr[1].items() if x<result[1][w])==39000
    for w,x in sr[2].items():
        if kind(w)=='B':
            assert sr[1][w[:6]]+x>=Q(1,84)+L(w)
    assert all(x<=result[1][w] for w,x in sr[1].items())
    assert sr[1]['002341']==Q(2,189)<Q(1,84)
    free=relax(doc,labels)
    assert free['layers'][0]==doc['layers'][0]
    new=check(free)
    assert not any(new[1].values())
    assert describe('new last layer',free,new)==[0,Q(9896,853125),Q(9896,853125)]
    assert max(new[2].values())==Q(40,819)
    for w,x in new[2].items():
        if kind(w)=='B':
            assert x==(Q(40,819) if L(w) else Q(3,112))
    print('PASS 8 x 19530 stops, exact joint laws, reachable states and first-layer identity')

if __name__=='__main__':main()
