"""Generate and validate the paper's small examples and exact primal/dual certificates."""
from pathlib import Path
import runpy,sys,json,hashlib
where=Path(__file__).resolve().parent
env=runpy.run_path(str(where/'test_envelope.py'))
globals().update({k:v for k,v in env.items() if not k.startswith('_')})
N=8
def segment(i,j,t):
    return [unit(i),tuple((1-t)*x+t*y for x,y in zip(unit(i),unit(j)))]
def seven():
    P=[profile((531,89,90,90))]
    for a,b,c in [(260,20,260),(50,40,355)]:
        P.extend(profile([a]+[b if i==j else c for i in range(3)]) for j in range(3))
    return P
def eleven():
    rows=[(8, 44, 10, 10),
          (58, 0, 7, 7),
          (57, 7, 0, 8),
          (57, 7, 8, 0),
          (61, 3, 4, 4),
          (12, 1, 53, 6),
          (12, 1, 6, 53),
          (11, 1, 49, 11),
          (12, 48, 1, 11),
          (9, 48, 9, 6),
          (60, 2, 1, 9),
          (60, 4, 7, 1),
          (60, 6, 5, 1)]
    return [profile([12*x+1 for x in t]) for t in rows]
def strict11():
    rows=[(38, 229, 43, 58),
          (310, 5, 16, 37),
          (304, 20, 1, 43),
          (283, 41, 43, 1),
          (313, 11, 13, 31),
          (68, 14, 258, 28),
          (71, 11, 10, 276),
          (58, 11, 255, 44),
          (52, 265, 7, 44),
          (59, 265, 29, 15),
          (310, 11, 7, 40),
          (310, 14, 25, 19),
          (310, 35, 16, 7)]
    return list(map(profile,rows))
def strict10():
    rows=[(6, 117, 30, 27),
          (111, 3, 37, 29),
          (109, 28, 7, 36),
          (111, 26, 37, 6),
          (125, 12, 23, 20),
          (10, 9, 138, 23),
          (10, 9, 26, 135),
          (10, 5, 134, 31),
          (11, 126, 35, 8),
          (19, 130, 17, 14)]
    return list(map(profile,rows))
def optimal10():
    rows=[(2, 31, 31, 32),
          (31, 31, 2, 32),
          (31, 2, 31, 32),
          (70, 7, 7, 12),
          (7, 7, 70, 12),
          (7, 70, 7, 12),
          (5, 40, 40, 11),
          (40, 40, 5, 11),
          (40, 5, 40, 11),
          (29, 29, 31, 7),
          (6, 7, 7, 76)]
    return list(map(profile,rows))
def low8():
    return [profile([1 if i==j else 3 for j in range(3)]+[1]) for i in range(3)]
def centroid(P):
    return tuple(sum(z)/len(P) for z in zip(*P))
def designs():
    yield 'constant',0,[bar],False
    yield 'second',8,[bar,bar],True
    for value,num in [(6,3),(8,6),(11,7),(12,8)]:
        yield 'edge'+str(value),value,segment(2,1,Q(num,8)),False
    yield 'pair10',10,[profile((9,9,1,1)),profile((1,1,9,9))],False
    yield 'tri8',8,low8(),False
    yield 'tri16',16,low8(),True
    yield 'graph16',16,low8()+[centroid(low8())],True
    yield 'four',8,[tuple(Q(3,16)+t/4 for t in unit(i)) for i in I],False
    for expected,P in triples():
        if min(map(min,P))>0:yield 'three'+str(expected),expected,P,False
    yield 'seven',9,seven(),False
    yield 'eight',17,seven()+[bar],True
    yield 'ten',10,optimal10(),False
    yield 'eighteen',18,optimal10()+[bar],True
    yield 's10',10,strict10(),False
    yield 's18',18,strict10()+[bar],True
    yield 's11',11,strict11(),False
    yield 's19',19,strict11()+[bar],True
    yield 'cost11',11,eleven(),False
    yield 'cost19',19,eleven()+[bar],True
    yield 'thirteen',12,large(),False
    yield 'fourteen',20,large()+[bar],True
def pairs(P,mixed):
    changed=profile((1,2,3,4))
    return [(p,changed if mixed and j==len(P)-1 else bar) for j,p in enumerate(P)]
def payload(item):
    return (json.dumps(item,separators=(',',':'),sort_keys=True,default=str)+'\n').encode()
def fixture(label,filename,data,write):
    f=where/'certificates'/(label+filename+'.json')
    if write and not f.exists():
        with f.open('xb') as fh:fh.write(data)
    assert f.read_bytes()==data,f
    return hashlib.sha256(data).hexdigest()
def run():
    write='--write' in sys.argv
    hashes=[]
    tests=0
    if '--models' in sys.argv:
        render=runpy.run_path(str(where/'machines.py'))['audit']
    for label,expected,P,mixed in designs():
        points=pairs(P,mixed)
        doc=certificate(points)
        cost,family=check(points,doc)
        assert cost==expected,(label,cost,expected)
        raw=payload(points)
        assert points==profiles(json.loads(raw))
        a=fixture(label,'',raw,write)
        b=fixture(label,'-proof',payload(doc),write)
        print('PASS case',label,cost,len(P),a,b,flush=True)
        hashes.extend((a,b))
        if label in ('tri8','tri16','graph16','four','seven','eight','ten','eighteen','s10','s11','s18','s19','cost11','cost19','thirteen','fourteen'):
            lower=[]
            for j in range(len(P)):
                V=points[:j]+points[j+1:]
                c,_=check(V,certificate(V))
                lower.append(c)
                assert c<cost
            print('PASS all deletions',label,lower,flush=True)
        if '--models' in sys.argv:
            samples=render(points,doc,range(len(P)))
            tests+=len(samples)
    print('PASS',len(hashes)//2,'examples and certificates, decoded',tests,'machines')
if __name__=='__main__':run()
