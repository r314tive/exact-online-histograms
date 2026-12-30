"""Small transparent mixed-radix construction. For mathematical examples only.
Words are in forward time. A zero creates a new label even if masses coincide.
"""
from collections import Counter
import itertools,math,sys
from pathlib import Path
if not __debug__:raise SystemExit('Run with assertions enabled')
sys.path.insert(0,str(Path(__file__).resolve().parent))
import ref10 as R
from edge import wire,reject
from factorials import cardinality
from minimum import count,product


def decode(distances):
    labels=[]
    fresh=0
    for i,d in enumerate(distances):
        if not 0<=d<=i:raise ValueError((i,d))
        if d:labels.append(labels[i-d])
        else:
            labels.append(fresh)
            fresh+=1
    return tuple(labels)


def choices(word,base=None):
    if base is not None and base<2:raise ValueError('base below 2')
    seen={}
    out=[]
    for i,a in enumerate(word):
        if a not in seen:
            if a!=len(seen):raise ValueError('noncanonical word')
            seen[a]=[]
            out.append((0,))
        else:
            # At equal length, nearest comes first. The local nearest code is digit 0.
            loc=seen[a]
            if base is not None:
                limit=base
                while limit<=i-loc[-1]:limit*=base
                options=tuple(i-j for j in reversed(loc) if i-j<limit)
            else:options=tuple(i-j for j in reversed(loc))
            out.append(options)
        seen[a].append(i)
    return out


def rank(options,ds):
    z=0
    for os,d in zip(options,ds,strict=True):z=z*len(os)+os.index(d)
    return z


def unrank(options,z):
    ds=[]
    for os in reversed(options):
        z,digit=divmod(z,len(os))
        ds.append(os[digit])
    if z:raise ValueError('index outside range')
    return tuple(reversed(ds))


def small():
    words=inputs=sole=0
    for n in range(10):
        families={}
        for ds in itertools.product(*(range(i+1) for i in range(n))):
            families.setdefault(decode(ds),[]).append(ds)
            inputs+=1
        for word,group in families.items():
            words+=1
            sizes=Counter(word)
            assert len(group)==cardinality(Counter(sizes.values()))
            unique=max(sizes.values(),default=0)<=2
            assert unique==(len(group)==1)
            sole+=int(unique)
            # Use base three so the byte budget varies even for very short words.
            cost=lambda ds:sum(1+(d>=3) for d in ds)
            shortest=min(map(cost,group))
            for base in (None,3):
                allowed=[ds for ds in group if base is None or cost(ds)==shortest]
                options=choices(word,base)
                assert math.prod(map(len,options))==len(allowed)
                indices=set()
                for ds in allowed:
                    z=rank(options,ds)
                    assert 0<=z<len(allowed) and z not in indices and unrank(options,z)==ds
                    indices.add(z)
                assert len(indices)==len(allowed)
            valid=0
            for ds in group:
                try:code=R.transform(bytes(ds))
                except ValueError:continue
                assert R.transform(code,True)==bytes(ds) and rank(options,ds)==0
                narrow,free=count(bytes(ds),False,3)
                assert product(narrow)==len(allowed) and product(free)==len(group)
                valid+=1
            assert valid==1
    assert (inputs,words,sole)==(409114,26443,3736)
    print('PASS 0..9 lengths',inputs,'distance strings',words,'label words',sole,'unique')
    print('PASS rank and unrank for arbitrary targets and for the shortest total length in base 3')


def thresholds():
    for k in (128,16384):
        for i in (k-1,k,k+1):
            # The final occurrence can point to position 1 or 0.
            ds=(0,1)+(0,)*(i-2)+(i-1,)
            word=decode(ds)
            options=choices(word,128)
            narrow,free=count(b''.join(map(wire,ds)),False)
            assert len(options[-1])==product(narrow)==(1 if i==k else 2)
            assert product(free)==2 and rank(options,ds)==0 and unrank(options,0)==ds
    print('PASS distances straddling both width thresholds')
    ds=bytes([0,0,0,0,4,0,0,0,4])
    assert len(choices(decode(ds),2)[-1])==1
    assert count(ds[:-1],False,2)[0]==Counter({1:1})
    reject(lambda:count(ds,False,2),'three-digit model exceeded')
    reject(lambda:count(b'',False,1),'base below 2')
    reject(lambda:choices([1]),'noncanonical word')
    print('PASS three-digit guard including a fourth digit outside the model')


if __name__=='__main__':
    small()
    thresholds()
