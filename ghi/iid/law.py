"""Exact finite distribution of the read saving. CPython 3.11+, no packages.

No paths of a random policy are simulated. The quantity whose distribution is
computed is first averaged over private coins, for each fixed input word.
"""
from collections import Counter
from fractions import Fraction as F
import hashlib
from math import comb, factorial, lcm, prod
import sys

K = 5
D = 15
BASE = lcm(*(comb(n, K) for n in range(K,D+1)))
UNIT = [0 if i<K else BASE//comb(i+1, K) for i in range(D)]
FINGERPRINT = '436b70bb00dfe69ffa4595ba67bf71c2a2b79a9bad8a6068c7438baab03d32d0'


def require(ok, *message):
    if not ok:
        raise ValueError(message)


def encode(hist):
    return ''.join(f'{k},{v}\n' for k,v in sorted(hist.items())).encode('ascii')


def word(s):
    require(len(s)<=D and all(c in 'ABCDE' for c in s),s)
    x = [0]*K
    score = 0
    for i,c in enumerate(s):
        score += prod(sorted(x)[:-1])*UNIT[i]
        x[ord(c)-65] += 1
    return F(score,BASE)


def paths():
    """States remember both the sorted multiplicities and the entire score."""
    now = {((0,)*K,0):1}
    by_length = []
    for i in range(D):
        after = Counter()
        scores = Counter()
        for (x,z),n in now.items():
            w = z + UNIT[i]*prod(x[:-1])
            scores[w] += n*K
            for j in range(K):
                h = list(x)
                h[j] += 1
                after[tuple(sorted(h)),w] += n
        require(sum(scores.values())==sum(after.values())==K**(i+1),i)
        now = after
        by_length.append(scores)
    return by_length


def compositions(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for rest in compositions(n-i,k-1):
                yield (i,*rest)


def assign(v):
    return factorial(sum(v))//prod(map(factorial,v))


def late_words():
    """A second count without sorting or matching transition orbits.

    Condition on the first time all letters have appeared. The new label
    has a multiplicity of one. Enumerate every remaining ordered suffix.
    """
    hist = Counter()
    # The last input letter has no influence on the final read decision.
    hist[0] = K*sum((-1)**(i+1)*comb(K,i)*(K-i)**(D-1) for i in range(1,K+1))
    def visit(t,v,cost,weight):
        cost += UNIT[t]*prod(v)//max(v)
        if t==D-1:
            hist[cost] += weight
            return
        for j in range(K):
            v[j] += 1
            visit(t+1,v,cost,weight)
            v[j] -= 1
    for t in range(K,D):
        for y in compositions(t-K,K-1):
            counts = [1+a for a in y]
            visit(t,[*counts,1],0,K*assign(counts)*K)
    return hist


def moments():
    """Compute first and second sums by pairs of prefix lengths.
    This count keeps the five labels distinct. The shorter prefix must
    contain every letter to make a nonzero product.
    """
    def g(v):
        return min(prod(v[:i]+v[i+1:]) for i in range(K))
    a = b = pairs = 0
    for n in range(K,D):
        biased = F(0)
        first = 0
        for z in compositions(n-K,K):
            x = tuple(t+1 for t in z)
            a1 = assign(x)*UNIT[n]*g(x)
            first += a1
            biased += F(assign(z),1+max(z))
            for k in range(n,D):
                for v in compositions(k-n,K):
                    y = tuple(i+j for i,j in zip(x,v))
                    b += (1 if k==n else 2)*a1*assign(v)*UNIT[k]*g(y)*K**(D-k)
                    pairs += 1
        require(first == UNIT[n]*(factorial(n)//factorial(n-K))*biased, 'occupancy check',n)
        a += first*K**(D-n)
    return a,b,pairs


def quantile(hist,num,den):
    cumulative = 0
    total = sum(hist.values())
    for key,count in sorted(hist.items()):
        cumulative += count
        if cumulative*den >= num*total:
            return key
    raise ValueError('quantile')


def summarize(rows):
    hist = rows[-1]
    require(BASE == 72072 and len(rows)==15 and len(hist)==8035,'support')
    h = hashlib.sha256(encode(hist)).hexdigest()
    require(h == FINGERPRINT, 'distribution hash')
    points = sum(hist.values())
    require(points==K**D and hist[0]==6472557125 and
            max(hist)==30482 and hist[max(hist)]==8640000,'extrema')
    q = [quantile(hist,t,1000) for t in (100,250,500,750,900,950,975,990,999)]
    require(q==[0,420,2624,6594,11782,15154,23614,26202,29522],'quantiles')
    s1 = sum(k*v for k,v in hist.items())
    s2 = sum(k*k*v for k,v in hist.items())
    require((s1,s2)==(140252800241400,1630859637166535400),'moments')
    first = F(s1,BASE*points)
    square = F(s2,BASE**2*points)
    reservoir = sum(F(min(i,K),i) for i in range(1,D+1))
    require(first == F(3035774897,47607421875) and reservoir==F(733295,72072),'Lean values')
    print('PASS 15 horizons, 30517578125 words, 8035 values, distribution SHA-256',h)
    print('PASS scaled sums',s1,s2,'scale',BASE)
    print('mean',first,'second',square,'variance',square-first*first)
    print('reservoir',reservoir,'reads',reservoir-first,'relative saving',first/reservoir)
    print('quantiles 100,250,500,750,900,950,975,990,999 per 1000',q)
    print('minimum',0,hist[0],'maximum',F(max(hist),BASE),hist[max(hist)])
    examples = {'ABCDEABCDEABCDE':F(15241,36036),'AAABBBCCCDDDEEE':F(9,286),
                'ABCDEAAAAAAAAAA':F(68,273),'AAAAAAAAAAABCDE':F(0)}
    for k,v in examples.items():
        require(word(k)==v,k)
        print('word',k,v)
    return s1,s2


def main():
    if len(sys.argv)!=1:
        raise SystemExit('Use python3 -IBS iid/law.py')
    rows = paths()
    sums = summarize(rows)
    a,b,pairs = moments()
    require((a,b)==sums and pairs==92378,'second method')
    print('PASS two moments independently checked from',pairs,'pairs of labelled compositions')
    hist = late_words()
    require(hist==rows[-1] and hashlib.sha256(encode(hist)).hexdigest()==FINGERPRINT,
            'third method')
    print('PASS the full distribution from first coverage and direct suffix enumeration')


if __name__ == '__main__':
    main()
