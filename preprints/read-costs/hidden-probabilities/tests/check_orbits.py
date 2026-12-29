"""Synthetic tests for D15Q2. No access to real certificate files."""
from collections import Counter
from fractions import Fraction
from itertools import product, permutations, combinations
from pathlib import Path
from unittest.mock import patch
from io import BytesIO
import hashlib, json, math, sys, platform, lzma, struct

if not __debug__:
    raise SystemExit("use default Python without -O")
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
Q = ROOT / "codec"
K = ROOT
sys.path.insert(0, str(Q))
import unmix as u, mixed as m, audit_new as audit

def digest(blob):
    return [len(blob), hashlib.sha256(blob).hexdigest()]

def metadata():
    print("environment", platform.system(), platform.mac_ver()[0], platform.machine(), sys.version.split()[0])
    for path in [Q / p for p in ("mixed.py","unmix.py","audit_new.py","verified.json")] + [
        K / "convert" / p for p in ("verify_fold.py", "reference.json", "stream_json.py", "bind.py")]:
        print(digest(path.read_bytes())[1], path.relative_to(ROOT))
    packed = json.loads((Q / "verified.json").read_bytes())
    refs = {k.split("-")[1]:v for k,v in json.loads((K / "convert/reference.json").read_bytes()).items()}
    assert set(packed)==set(refs) and len(packed)==7
    for case in refs:
        for field in ("raw","records","derived"):
            assert packed[case][field]==refs[case][field]
    print("PASS metadata only, records derived raw F1 V3",
          *(sum(x[field] for x in refs.values()) for field in ("records","derived")),
          *(sum(x[field][0] for x in data.values()) for field,data in
            [("raw",refs),("packed",refs),("packed",packed)]))

A=range(5)
OLD = [bytes(x) for x in product(A,repeat=5) if sum(x)==4]
def inc(z,a):
    return bytes(z[i] + int(i==a) for i in A)
def labels(prefix=(0,)):
    if len(prefix)==5:
        yield prefix
    else:
        for i in range(max(prefix)+2):
            yield from labels((*prefix,i))
def canonical_context(c,g,h):
    # Equivalent to lexicographically minimal (g,h) under the stabilizer of c.
    seen={}
    for i in A:
        key=(g[i],h.index(i) if i in h else len(h))
        if c[i] in seen and seen[c[i]]>key:
            return False
        seen[c[i]]=key
    return True

def canonical_test():
    n=0
    for case in m.NAMES:
        c=tuple(map(int,case))
        maps=[]
        for p in permutations(A):
            if tuple(c[i] for i in p)!=c:
                continue
            maps.append((tuple(p.index(i) for i in A),bytes.maketrans(bytes(A),bytes(p))))
        for pattern in labels():
            g=bytes(x%2 for x in pattern)
            for h in (b"",bytes(pattern[:4]),bytes(reversed(pattern[:4])),bytes((5,3,5,4))):
                smallest=min((bytes(g[i] for i in inv),h.translate(p)) for inv,p in maps)
                assert canonical_context(c,g,h)==((g,h)==smallest)
                n+=1
    print("PASS proposed raw context canonicality test vs forward permutations",n)
def partitions():
    total=Counter()
    assert len(OLD)==70
    for part in labels():
        total["partitions"]+=1
        # Generate the stabilizer by acting forward on coordinates.
        perms = [p for p in permutations(A) if all(part[i]==part[p[i]] for i in A)]
        def image(z,p):
            v=bytearray(5)
            for i in A:
                v[p[i]]=z[i]
            return bytes(v)
        multi = [x for x in sorted(set(part)) if part.count(x)>1]
        c = b"\x01"*5
        h = bytes(i for i in A if part.count(part[i])==1)[:4] or b"\x05"
        g = bytes(multi.index(x) if x in multi else 0 for x in part)
        blocks=m.group(c,g,h)
        assert audit.part(c,g,h)==part
        first,images=m.table(blocks)
        pairs,size,minimum,extent,r=audit.orbit_tables(part)
        assert r==len(set(part))
        old={}; action={}; wide_keys={}; sigs=set()
        for z in OLD:
            O={image(z,p) for p in perms}
            j=audit.ID[min(O)]
            assert size[j]==len(O)
            old[j]=O
            for a in A:
                D={(p[a],image(z,p)) for p in perms}
                jj,sig,k,factor,wide=pairs[a,z]
                assert jj==j and k==len(D) and wide==(max(z)>1)
                assert factor==tuple(sum(b==b0 for b,_ in D) for b0 in A)
                assert all(pairs[d][1]==sig for d in D)
                action[a,z]=D
                assert all(max(x)>1 for _,x in D)==wide
                if (a,z)==min(D):
                    assert sig not in sigs
                    sigs.add(sig)
                    if wide:
                        wide_keys[a,inc(z,a)]=m.IDX[min(O)]
                total["cells"]+=1
        assert first==wide_keys
        assert { (a,y):i for a,items in enumerate(images) for i,y in items }==wide_keys
        assert all(list(items)==sorted(items,key=lambda pair:pair[1]) for items in images)
        # Check MinSize and extra for single old orbits and all unions of two.
        # For a nonconstant z no action orbit at fixed z exhausts all five actions.
        spans={}
        for j,O in old.items():
            spans[j]=set()
            local=set()
            for z in O:
                for a in A:
                    D=action[a,z]
                    assert any((b,z) not in D for b in A)
                    spans[j].add(sum((a,t) in D for t in O))
                    local.add(pairs[a,z][1])
            assert sum(local)==extent[j] and min(spans[j])==minimum[j]
        wide=[j for j,O in old.items() if max(next(iter(O)))>1]
        for t in (1,2):
            for B in combinations(wide,t):
                n=sum(size[j] for j in B)
                hdiag=sum(extent[j].bit_count() for j in B)
                assert (hdiag-r-t+1==0)==(n==1)
                corner=[s for j in B for s in spans[j] if s<n]
                if n>1:
                    assert min(corner)==min(minimum[j] for j in B) and min(corner)*2<=n
                else:
                    assert not corner
                total["support_examples"]+=1
    assert total["partitions"]==52 and total["cells"]==18200
    print("PASS independent forward action and minimum",dict(total))

class Memory:
    def __init__(self,data):
        self.data=data
    def __truediv__(self,key):
        return self
    def open(self,mode):
        assert mode=="rb"
        return BytesIO(self.data)
    def read_text(self,**kwargs):
        return self.data.decode()
    def stat(self):
        from types import SimpleNamespace
        return SimpleNamespace(st_size=len(self.data))

def must_fail(reason,fun):
    try:
        fun()
    except (ValueError,AssertionError) as err:
        assert reason in str(err), (reason,str(err))
    else:
        raise AssertionError("accepted "+reason)

def compact(x):
    return json.dumps(x,separators=(",",":")).encode()
def line(n):
    return str(n).encode()+b"\n"
case="50000"
name=m.NAMES[case]
c=bytes(map(int,case))
R=m.META[name]["scale"]
D=10**12*R
def packet(label,frames):
    out=label+b"\n50000\n"+line(R)
    for sign,frame in frames:
        compressed=lzma.compress(frame,preset=0)
        out+=line(sign*len(compressed))+compressed
    return out+b"0\n"
def f1(rows):
    # One row per frame, no prefix sharing, no weight references, tiny varints.
    frames=[]
    for k,w in rows:
        key=b"["+compact(k)[:-1]
        assert len(key)<128
        f=bytes([1,1,0,1,len(key),len(key)])+key+bytes([1,0])+struct.pack("<QQ",*divmod(w,R))
        frames.append((1,f))
    return packet(b"D15F1",frames)
def decode_q(blob):
    stats={}
    return b"".join(u.decode(BytesIO(blob),case,stats)),stats
def compose(rows):
    raw=f1(rows)
    ref={"records":len(rows),"packed":digest(raw),"scale":R}
    with patch.dict(m.META,{name:ref}):
        parts=list(m.bundled(case,raw))
    return parts,raw,ref
def q2(parts,boundaries=()):
    archive={}
    enc=m.Encoder(R,archive)
    frames=[]
    for i,part in enumerate(parts,1):
        enc.add(*part)
        if i in boundaries or i==len(parts):
            frames.append((1 if enc.part else -1,enc.payload()))
            enc=m.Encoder(R,archive)
    return packet(b"D15Q2",frames),frames
def audit_rows(raw,ref):
    class Inputs:
        def __truediv__(self,key):
            if key=="convert/reference.json": return Memory(compact({name:ref}))
            if key=="cert": return Memory(raw)
            raise KeyError(key)
    with patch.object(audit,"KIT",Inputs()), patch.object(audit,"data",lambda *args:
            m.literalgroups(BytesIO(raw.split(b"\n",3)[3]),R)):
        return audit.run(case)
def x(g,a,z,h=()):
    return ["X",list(g),list(h)+[a],list(z if a==-1 else inc(z,a))]
def check_samples():
    g=(0,1,1,1,2)
    z0=(4,0,0,0,0)
    z1=(3,0,0,1,0)
    z2=(1,1,1,1,0)
    # One S3 block. The orbit of z1 splits into two cells at action 1.
    def read(a):
        old=[(z0,D),(z1,D//7+11),(z2,D)]
        if a==1:old.append(((3,1,0,0,0),D//7+11))
        return sorted((x(g,a,z),w) for z,w in old)
    forced=(x((7,0,0,0,0),-1,(5,0,0,0,0)),0)
    partial=(x((6,0,0,0,0),-1,(5,0,0,0,0)),D)
    literal=(["b",1,[0,0,0,0,0]],D)
    rows=[literal,forced]+read(0)+[partial]+read(1)+read(4)
    parts,raw,ref=compose(rows)
    assert [p[0] for p in parts]==[0,2,4,1,4]
    stats,_=audit_rows(raw,ref)
    assert (stats["repeated_seeds"],stats["repeated_expanded"],stats["repeated_orbits"])==(2,20,7)
    # The forced skip precedes the partial contributor. Its multiplicity is seven.
    v=Fraction(72072*math.comb(12,5),math.comb(13,5))-7
    expected=compact([(k,str(Fraction(w,D) if w else v)) for k,w in rows])
    assert b"".join(m.base.decode(BytesIO(raw),{}))==expected
    for mask in range(1<<(len(parts)-1)):
        quota=[i+1 for i in range(len(parts)-1) if mask>>i & 1]
        blob,frames=q2(parts,quota)
        got,s=decode_q(blob)
        assert got==expected and s=={"records":len(rows),"derived":1}
    blob,frames=q2(parts,[3])
    assert [sign for sign,_ in frames]==[-1,1]
    assert list(u.fields(frames[1][1]))[3]==bytes([32+2+16])
    print("PASS 13 rows, 16 frame layouts, mixed singles and seeds, sharing, cross-frame reference, residual, direct JSON")
    # Check pinned behavior with an in-memory miniature reference.
    fref=dict(ref,raw=digest(expected),derived=1)
    qref={"packed":digest(blob),"raw":digest(expected),"derived":1,"records":len(rows)}
    with patch.object(m,"HERE",Memory(compact({case:qref}))), patch.dict(m.META,{name:fref}):
        assert u.check(Memory(blob),case,BytesIO(expected))==qref
        must_fail("compressed file differs",lambda:u.check(Memory(blob+b"x"),case))
        must_fail("canonical byte difference",lambda:u.check(Memory(blob),case,BytesIO(b"!"+expected[1:])))
        # A late digest mismatch happens after the bytes were sent.
        bad=dict(fref,raw=digest(b"different"))
        with patch.dict(m.META,{name:bad}), patch.object(sys,"stdout") as out:
            must_fail("raw changed",lambda:u.check(Memory(blob),case,None,True))
            assert out.buffer.write.call_args.args[0]==expected
    print("PASS guard on packed bytes, direct comparison, final raw check. Observed stdout before final raw check.")
    def replace_col(frame,num,col):
        columns=list(u.fields(frame))
        columns[num]=col
        return m.HEADER.pack(*map(len,columns))+b"".join(columns)
    first,second=(payload for sign,payload in frames)
    must_fail("uninitialized orbit",lambda:decode_q(packet(b"D15Q2",[(1,second)])))
    must_fail("partial frame flag",lambda:decode_q(packet(b"D15Q2",[(-1,first),(-1,second)])))
    must_fail("invalid weight index",lambda:decode_q(packet(b"D15Q2",
              [(-1,first),(1,replace_col(second,4,b"\x01\x01"))])))
    must_fail("duplicate orbit seed",lambda:decode_q(packet(b"D15Q2",
              [(-1,first),(-1,first),(1,second)])))
    must_fail("illegal action",lambda:decode_q(packet(b"D15Q2",
              [(-1,first),(1,replace_col(second,3,bytes([32+4])))])))
    must_fail("trailing bytes",lambda:decode_q(blob+b"!"))
    must_fail("incomplete action",lambda:compose([k for k in read(1) if k[0][-1]!=[3,2,0,0,0]]))
    print("PASS rejects orphan ref, wrong partial flag, bad frame-local distance, duplicate seed, nonrepresentative action, trailing data, missing diagonal cell")
    # Projecting a single action can be lossless yet fail the global tying test.
    one=read(0)
    lone=[r for r in one if r[0][-1]==[5,0,0,0,0]]
    for record in [lone, lone+[partial]+lone]:
        partial_parts,small,small_ref=compose(record)
        tiny,_=q2(partial_parts,[1])
        assert decode_q(tiny)[0]==compact([(k,str(Fraction(w,D))) for k,w in record])
        must_fail("missing action" if len(record)==1 else "",lambda:audit_rows(small,small_ref))
    print("BOUNDARY incomplete action cover and repeated context/action are losslessly decoded. Both rejected by the source audit.")
    # An impossible response can still be mirrored at every representative.
    invalid=[(x((0,0,0,0,0),a,(0,0,0,0,4)),D) for a in (0,1)]
    invalid.append((x((0,0,0,0,0),1,(0,4,0,0,0)),D))
    invalid.sort()
    pp,rr,ref2=compose(invalid)
    must_fail("unavailable",lambda:audit_rows(rr,ref2))
    assert decode_q(q2(pp)[0])[1]["records"]==3
    print("PASS rejected unavailable old response in the support audit")
    malformed=[(0,b"[[,",b"",1,0,0,[D])]
    badjson=decode_q(q2(malformed)[0])[0]
    must_fail("",lambda:json.loads(badjson))
    print("BOUNDARY literal prefix alone does not ensure JSON validity",badjson)
    # A complete, tied table can fail to encode if runs split *support*.
    r0=[(x(g,a,z0),D) for a in (0,1,4)]
    r1=[pair for a in (0,1,4) for pair in read(a) if pair[1]!=D]
    split,raw,ref=compose(r0+[partial]+r1)
    assert audit_rows(raw,ref)[0]["repeated_seeds"]==2
    must_fail("changed orbit weights across runs",lambda:q2(split,[1]))
    print("BOUNDARY two complete tied seed supports in separate runs pass the support audit but the encoder requires identical seeds.")
    # Counting raw contexts is different from counting orbits of contexts.
    g2=(0,1,1,2,1)  # g renamed by exchanging 3 and 4
    assert canonical_context(c,g,()) and not canonical_context(c,g2,())
    grouped,raw,ref=compose(r0+[(x(g2,a,z0),D) for a in (0,1,3)])
    must_fail("histogram",lambda:audit_rows(raw,ref))
    assert decode_q(q2(grouped)[0])[1]["records"]==6
    print("PASS rejected noncanonical relabeling of a context in the support audit")
    # Old histograms omitting exactly j, with weights 2 on a=j and 1 elsewhere.
    # Source stabilizer S4, representatives a=0,1. The row sum of this block is 6.
    g3=(0,1,1,1,1)
    simple=[]
    for a in (0,1):
        simple.append((x(g3,a,z0),D))
        for j in ((0,1) if a==0 else (0,1,2)):
            simple.append((x(g3,a,tuple(int(i!=j) for i in A)),D*(1+int(a==j))))
    smallparts,rr,ref2=compose(sorted(simple))
    tt,_=audit_rows(rr,ref2)
    assert tt["simple_entries"]==5 and tt["simple_variables"]==2 and not tt.get("small_tied")
    assert decode_q(q2(smallparts)[0])[1]["records"]==7
    print("BOUNDARY simple_variables counts occupied old-response orbits (2), even for an untied block with 5 diagonal entries.")
    # Mixed runs with only a simple mask, no seed, and a reference whose mask is empty.
    a0=[(x(g,0,z0),D)]
    a1=[(x(g,1,z0),D)]
    a4=[(x(g,4,z0),D)]
    ss=[(x(g,a,z2),D) for a in (0,1,4)]
    mixrows=ss+[partial]+a0+[literal]+a1+[forced]+a4
    p2,rr,ref2=compose(mixrows)
    assert audit_rows(rr,ref2)[0]["repeated_expanded"]==5
    tiny,ff=q2(p2,range(1,len(p2)+1))
    assert list(u.fields(ff[0][1]))[3]==bytes([0])
    assert list(u.fields(ff[-1][1]))[8]==bytes(12)
    assert decode_q(tiny)[0]==b"".join(m.base.decode(BytesIO(rr),{}))
    print("PASS simple-only run followed by first seed and two references with empty stored masks")
    # Explicit g[i]=5 and an earlier skip. Simple, full-support y exercises the extra term.
    zz=(5,0,0,1,1)
    all_one=(1,1,1,1,1)
    rows=[(x(zz,-1,all_one,(1,2)),0),(x(zz,-1,(5,0,0,0,0),(-1,2)),D)]
    p3,rr,ref3=compose(rows)
    inp=(10,1,1,1,1)
    extra=Fraction(72072*min(math.prod(inp[i]+int(i==a) for i in A) for a in A),math.comb(15,5))
    exp=compact([(rows[0][0],str(extra)),(rows[1][0],"1")])
    assert decode_q(q2(p3,[1])[0])[0]==b"".join(m.base.decode(BytesIO(rr),{}))==exp
    print("PASS histogram digit five vs earlier skip, common mass extra term at all-positive y")

if __name__=="__main__":
    metadata()
    partitions()
    canonical_test()
    check_samples()
    print("PASS orbit format controls")
