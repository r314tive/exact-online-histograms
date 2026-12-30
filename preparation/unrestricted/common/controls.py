"""Fault-injection controls. Only local copies in memory are modified."""
from pathlib import Path
from fractions import Fraction as Q
import copy, runpy, json
if not __debug__:raise SystemExit('enable assertions')
home=Path(__file__).resolve().parent
cx=runpy.run_path(str(home/'choice.py'))
env=cx['env']
check=env['check']
pts=env['profiles'](json.loads((home/'single.json').read_bytes()))
total=0
def rejects(tag,fn,errors=(AssertionError,ValueError)):
    global total
    try:fn()
    except errors as e:
        print('PASS rejected',tag,type(e).__name__)
        total+=1
        return
    raise AssertionError('false acceptance '+tag)

def corrupt(points,doc,name,path,value):
    q=copy.deepcopy(doc)
    t=q
    for k in path[:-1]:t=t[k]
    k=path[-1]
    if value is None:del t[k]
    else:t[k]=value
    rejects(name,lambda:check(points,q))

unit=cx['unit']
bar=cx['bar']
whole=[(unit(i),unit(5-i))for i in cx['I']]
families=[pts,whole]
for points in families:
    doc=env['certificate'](points)
    expected=8 if points==pts else 20
    assert check(points,doc)[0]==expected
    for name,key,val in [('price','price',14),('bool','price',True),
                         ('missing','fixed',None),('group','group','33'),
                         ('solution','solution',[]),('float','price',12.0)]:
        corrupt(points,doc,name,('p',key),val)
    if doc['p']['solution']:
        corrupt(points,doc,'infeasible point',('p','solution',0),'-1')
    if doc['p']['excluded']:
        key=next(iter(doc['p']['excluded']))
        corrupt(points,doc,'missing dual',('p','excluded',key),None)
    corrupt(points,doc,'q bit',('q',),8-int(doc['q']))
    rejects('wrong family',lambda:check(families[points==pts],doc))
    rejects('two goals',lambda:cx['construct'](points,190,[],doc))
for raw in [[],[[]],[[[1,0,0,0],[1,1,1,0]]],[[[1.0,0,0,0],[1,0,0,0]]],
            [[[True,0,0,0],[1,0,0,0]]],[[['-1',2,0,0],[1,0,0,0]]]]:
    rejects('profile domain',lambda:env['profiles'](raw))
rejects('duplicate key',lambda:json.loads('{"q":0,"q":8}',object_pairs_hook=env['unique']))
for index in [-1,True,2]:
    rejects('example index',lambda:cx['construct'](pts,None,[index]))
rejects('prescribed width 189',lambda:cx['construct'](pts,189,[]))
p,q=pts[0]
G=cx['profile_stats']([x for x,_ in pts])[0]
x=cx['tools']['stars'](p)
for selection in [(),G]:
    laws,T=cx['make'](x,q,cx['weights']([z for z,_ in pts],selection))
    ref=cx['check_prescribed']
    ref(laws,T,p,q)
    rejects('wrong q',lambda:ref(laws,T,p,unit(4)))
    rejects('wrong p',lambda:ref(laws,T,pts[1][0],q))
    drop=copy.deepcopy(T)
    del drop[next(iter(drop))]
    rejects('omitted branch',lambda:ref(laws,drop,p,q))
    bad=copy.deepcopy(T)
    loc=next(ab for ab,z in bad.items() if len(z)>1 and
             len({tuple(sorted(laws[j].items()))for j in z})>1)
    r=bad[loc]
    i=next(iter(r))
    j=next(j for j in r if laws[i]!=laws[j])
    shift=r[i]/2
    r[i]-=shift
    r[j]+=shift
    cx['valid'](laws,bad)
    rejects('different shares, same branch mass',lambda:ref(laws,bad,p,q))
    alt=laws.copy()
    alt[i],alt[j]=laws[j],laws[i]
    cx['valid'](alt,T)
    rejects('two interchanged label laws',lambda:ref(alt,T,p,q))
    bad2=copy.deepcopy(T)
    bad2[loc][i]+=Q(1,10**18)
    rejects('incorrect branch mass',lambda:cx['valid'](laws,bad2))
    broken=copy.deepcopy(laws)
    broken[i][next(iter(broken[i]))]+=Q(1,10**18)
    rejects('incorrect answer mass',lambda:cx['valid'](broken,T))
print('PASS falsifications',total)
