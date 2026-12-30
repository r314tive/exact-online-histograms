"""Optimal fixed bit erasures for scalar row weights 2^v and 3*2^v.

No assumptions on the sum that will be supplied by the decoder.
A and B are masks of levels offering an erased bit of each kind.
All arithmetic is integral. Position zero is the least significant bit.
"""
import functools
def check(ok,why):
    if not ok:raise ValueError(why)
def shift(c):return (c&-c).bit_length()-1

@functools.lru_cache(maxsize=16384)
def islands(p):
    # Split exactly at runs of at least two unoccupied levels.
    assert p>=0
    br=p & ~(p<<1) & ~(p<<2)
    result=[]
    while br:
        lo=br&-br
        br-=lo
        group=p&((br&-br)-1) if br else p
        p^=group
        result.append((group,lo.bit_length()-1,group.bit_length()-1))
    return tuple(result)

@functools.lru_cache(maxsize=16384)
def select(a,b):
    # Keep one representative for every available level. Double at
    # the last A in each component exactly when B is present there.
    chosen=b&~a
    for part,_,_ in islands(a|b):
        k=part&a
        if k:
            top=1<<(k.bit_length()-1)
            chosen|=b&top
    return a,chosen

def plan(lengths,m):
    """Output disjoint placements (field, local mask, factor, shift)."""
    check(len(lengths)==len(m),'length count')
    buckets={}
    for i,(n,c) in enumerate(zip(lengths,m)):
        if n>1 and (c not in buckets or n>buckets[c][0]):
            buckets[c]=n,i
    a=b=0
    for c,(n,i) in buckets.items():
        s=shift(c)
        odd=c>>s
        run=((1<<(n-1))-1)<<s
        if odd==1:a|=run
        elif odd==3:b|=run
        else:raise ValueError('unsupported multiplicity')
    a,b=select(a,b)
    unclaimed={1:a,3:b}
    assignments=[]
    # Stable longest-first tie-breaking by original field position.
    for c,(n,i) in sorted(buckets.items(),key=lambda z:(-z[1][0],z[1][1])):
        s=shift(c)
        odd=c>>s
        mask=(unclaimed[odd]>>s)&((1<<(n-1))-1)
        if mask:
            unclaimed[odd]^=mask<<s
            assignments.append((i,mask,odd,s))
    check(not (unclaimed[1]|unclaimed[3]),'uncovered selected bit')
    return a,b,tuple(assignments)

def decode(a,b,total):
    """Split the sum as u+3*v for u subset a and v subset b.

    A and B here are the selected levels. Distinct groups have no
    overlapping carries. Before a double, consume singleton levels
    in order. Above the double only B exists inside this group.
    """
    check(total>=0,'negative residual')
    if not b:
        check(not total&~a,'unsupported binary residual')
        return total,0
    x=y=0
    for part,lo,hi in islands(a|b):
        aa,bb=part&a,part&b
        z=total&((1<<(hi+3))-1)
        total-=z
        double=aa&bb
        check(not double or (double&(double-1)==0 and aa.bit_length()==double.bit_length()),
              'bad double')
        lower=part&(double-1)
        while lower:
            bit=lower&-lower
            lower-=bit
            check(z>=0 and not z&(bit-1),'invalid low sum')
            if z&bit:
                if aa&bit:x|=bit;z-=bit
                else:y|=bit;z-=3*bit
        if double:
            check(z>=0 and z%double==0,'bad shifted total')
            digit=(z//double)%3
            check(digit<=1,'invalid ternary residue')
            x|=digit*double
            z-=digit*double
            q,r=divmod(z,3)
            check(not r and not q&~(bb&-double),'invalid upper digits')
            y|=q
        else:check(z==0,'unused binary contribution')
    check(not total and not x&~a and not y&~b,'unconsumed sum')
    return x,y

def drop(q,mask):
    # Remove marked bits, preserving the order of the other bits.
    check(0<=mask<1<<(q.bit_length()-1),'leading bit removed')
    while mask:
        cut=mask&-mask
        q=(q&(cut-1))|((q>>1)&-cut)
        mask=(mask-cut)>>1
    return q
def scatter(q,mask):
    """Insert zeroes at the omitted positions in ascending order."""
    while mask:
        cut=mask&-mask
        q=(q&(cut-1))|((q&-cut)<<1)
        mask-=cut
    return q

