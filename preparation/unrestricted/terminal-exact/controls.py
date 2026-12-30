"""Falsification checks at the seventh and eighth stops, including two short words."""
from pathlib import Path
from fractions import Fraction as Q
import runpy,copy
if not __debug__:raise SystemExit('enable assertions')
g=runpy.run_path(str(Path(__file__).with_name('witness.py')))
A=g['A'];I=g['I'];Y=g['Y'];index=g['index']
W=g['Witness']()
p,q=g['unit'](1),g['unit'](4)
bar=g['bar']
verified=0
def rejects(tag,fun):
    global verified
    try:fun()
    except AssertionError:
        verified+=1
        print('PASS rejected',tag);return
    raise AssertionError('false acceptance '+tag)
def check(doc,p,q,n):
    assert doc['layers'][0]==W.base['layers'][0]
    return g['verify'](doc,p,q,n)
def mass(row):
    return sum(map(Q,row.values()),Q())
def law(t,k):
    return Q(t.get(str(k),0))
def next_mass(r,i,b):
    return law(r['next_skip'],i)+law(r['next_read'][b],i)
def at_word(d,word,k):
    assert len(word)==8
    first,middle,last=d['layers']
    h=first[index[tuple(sorted(word[:5]))]]
    z=Q()
    for i,r in enumerate(middle):
        t=next_mass(h,i,word[5])
        if not t:continue
        for j,s in enumerate(last):
            z+=t*next_mass(r,j,word[6])*law(s['read'][word[7]],k)
    return z
def trials():
    for name in g['engine']['families']:
        base,rows=W.table(name)
        n=int(name[-3:])
        v={'staticStar185':g['unit'](2),'staticPath185':g['engine']['path']}.get(name,p)
        d=g['interpolate'](base,rows,v,q)
        check(d,v,q,n)
        def wrong(tag,alter,source=d):
            bad=copy.deepcopy(source)
            alter(*bad['layers'])
            rejects(name+' '+tag,lambda:check(bad,v,q,n))
            return bad
        q2=bar
        rejects(name+' incorrect q',lambda:check(d,v,q2,n))
        rejects(name+' incorrect number of labels',lambda:check(d,v,q,n-1))
        def old_answers(h,m,r):
            for a,b in zip(m,W.base['layers'][1],strict=True):
                a['skip']=b['skip'];a['read']=b['read']
        b=wrong('original seventh replies',old_answers)
        k=88 if n>185 else 76
        w=tuple(map(int,'002234' if n>185 else '001244'))
        a=b['layers'][0][index[w[:5]]];m=b['layers'][1]
        assert next_mass(a,k,w[5])>0
        assert mass(m[k]['next_skip'])!=mass(m[k]['skip'])
        if n>185:
            assert (next_mass(a,k,w[5]),mass(m[k]['skip']),mass(m[k]['next_skip']))==(Q(1,6),Q(2,7),Q())
        print('Conflict after',w,'label',k,'probability',next_mass(a,k,w[5]),'stop',mass(m[k]['skip']),'continue',mass(m[k]['next_skip']))
        def mass_error(h,m,r):r[0]['skip']['0']='1/2'
        def wrong_law(h,m,r):r[0],r[1]=r[1],r[0]
        def wrong_state(h,m,r):h[0],h[1]=h[1],h[0]
        def negative(h,m,r):r[1]['read'][0]['0']='-1/4'
        def force_zero(h,m,r):r[1]['read'][0]['0']='0'
        def extra(h,m,r):r[3]['read'].append({})
        def cond(h,m,r):r[2]['skip']['126']='1/2'
        for f in (mass_error,wrong_law,wrong_state,negative,force_zero,extra,cond):wrong(f.__name__,f)
        if name=='one186':
            def freeze(h,m,r):m[45]['next_skip']=base['layers'][1][45]['next_skip']
            false=wrong('freeze row 45',freeze)
            word=tuple(map(int,'00023400'))
            k=index[tuple(map(int,'00023'))]
            ok=at_word(d,word,k);bad=at_word(false,word,k)
            assert (ok,bad)==(Q(3,28),Q(71,672))
            print('PASS 00023400 read 00023 expected',ok,'frozen',bad,'error',bad-ok)
    assert verified==41
    print('PASS all',verified,'negative controls')
if __name__=='__main__':trials()
