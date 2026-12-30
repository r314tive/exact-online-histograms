exec(open('geometry.py').read().rsplit("if __name__",1)[0])
cells=[(-1,-1),(-1,0),(0,-1),(0,0),(0,1),(1,-1),(-1,1),(1,0)]
a0=[mask(i for i,(x,y,z,t) in enumerate(Q0) if (y,z)==c)for c in cells]
def sizes(m):
    return [(v&m).bit_count() for v in a0]
def axis(m):
    L=sizes(m)
    return sum(bool(k)for k in L)<=7 and all(not L[d] or any(L[i]<2 for i in range(6) if i!=e)for d,e in [(6,5),(7,4)])
def anyaxis(m):
    return any(axis(k) for k in (m,rotate_mask(m),rotate_mask(rotate_mask(m))))
def reps(n):
    return [m for t in combinations(range(16),n) for m in [mask(t)] if minrep(m)]
def missing(m):
    return ' '.join(letter(Q0[i][:3])for i in bits(FULL^m))
def remain(n):
    return [m for m in reps(n)if not byplane(m) and not anyaxis(m)]
if __name__=='__main__':
    for n in range(15,9,-1):
        R=reps(n);B=remain(n)
        print(n,len(R),len(B))
        for m in B[:15]:
            print(m,missing(m),[sizes(k) for k in (m,rotate_mask(m),rotate_mask(rotate_mask(m)))])
