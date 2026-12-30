"""Falsification tests for the unified selector, gates and decoder.
In-memory mutations only. Every CLI failure must be a usage diagnostic.
"""
from pathlib import Path
from copy import deepcopy
from fractions import Fraction as Q
import json,sys,runpy,os,subprocess,gzip
from hashlib import sha256
if not __debug__:raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
env=runpy.run_path(str(here/'products.py'))
sec=env['sec']
c=env['c']
rad=c['s']['rad']
enc=sec['normalize']
v='1,0,0,0'
w='0,1,0,0'
r='0,0,1,0'
u='0,0,0,1'
P='1/2,1/6,1/9,2/9'
T='2/5,1/5,1/10,3/10'
p,q=map(sec['vector'],(P,T))
n=0
def expect(desc,fn):
    global n
    try:fn()
    except AssertionError:
        n+=1
        print('PASS rejected',desc,flush=True)
    else:raise AssertionError('mutant accepted: '+desc)
def invalid(name,*args):
    global n
    z=subprocess.run([sys.executable,'-IBS',str(here/(name+'.py')),*args],capture_output=True)
    assert z.returncode==2 and b'error:' in z.stderr and not z.stdout and b'Traceback' not in z.stderr,(name,args,z.returncode,z.stderr[-800:])
    print('PASS invalid',name,' '.join(args),flush=True)
    n+=1
def bad_cli():
    for N,b,extra in [(186,'1',()),(190,'1',()),(187,'1/44',()),(187,'1/42',('--price21',)),
                      (188,'1/45',()),(188,'1/44',('--price21',)),(189,'1/45',()),
                      (189,'1/44',('--price21',)),(188,'Ba',()),(188,'Bp',('--price21',)),
                      (189,'Ba',('--price21',)),(187,'Bc',()),(188,'0',()),(189,'9/0',())]:
        invalid('products','--emit',str(N),b,v,w,'--exact',*extra)
    for x in ('0,0,0,0','1/0,0,0,0','1/2,3/4,0,0','-1,2,0,0','1,0,0'):
        invalid('products','--emit','188','Bc',x,w)
    invalid('products','--price21')
    invalid('products','--exact')
    invalid('products','--all','--emit','188','1/44',v,w)
    invalid('retain','--emit','3/100',v,w)
    invalid('retain','--emit','1/30',v,w)
    invalid('closed','--emit','1/24',v,w)
    invalid('closed','--emit','1/10',v,w,'--power','0')
    invalid('closed','--emit','1/6',v,w,'--point',v,'--star',u)
    invalid('queries','--basis','0')
    invalid('queries','--emit','2','1/2',v,w)
    invalid('queries','--emit','1','1/8',v,w,'--hidden','--known',v,'--known',w,'--known',r,'--known',u)
    invalid('blocks','--emit','187','1','1/2',v,w)
    invalid('blocks','--emit','189','0','1/9',v,w)
    invalid('blocks','--emit','188','1','1',v,w)
    invalid('blocks','--emit','189','2','5',v,w)
    invalid('blocks','--emit','189','2','1/4',v,w,'--hidden','--four')
    invalid('coins','--budget','9','3','0','9')
    invalid('coins','--budget','-1','1','0','0')
    assert n==37
def law(name):
    raw=gzip.decompress((here.parent/(name+'.json.gz')).read_bytes())
    print('witness',name,sha256(raw).hexdigest())
    return json.loads(raw,object_pairs_hook=rad['strict'])[0]
def transfer(obj,part):
    # Reallocate mass in a single non-singleton row. Preserve both the
    # row sum and the support. All entries remain strictly positive.
    alt=deepcopy(obj)
    j=1 if part=='next_read' else 2
    for row in alt['layers'][j]:
        for block in (row['read']if part=='read'else [row['skip']]if part=='skip'else row['next_read']):
            if len(block)<2:continue
            u,v=list(block)[:2]
            a,b=map(rad['parts'],(block[u],block[v]))
            x=rad['mul'](a,Q(18,19))
            y=rad['plus'](b,rad['mul'](a,Q(1,19)))
            assert rad['plus'](a,b)==rad['plus'](x,y)
            for k,(A,B)in ((u,x),(v,y)):block[k]=str(A)+('~'+str(B)if B else '')
            assert alt!=obj
            return alt
    raise LookupError(part)
def wrong_data():
    assert c['early'](law('beyond-t/k6-x4'))
    expect('positive stop-seven loss despite correct reads',lambda:c['early'](law('blind-ceiling/km4-table')))
    for N,b,cap in [(188,'Bc',False),(188,'Bp',False),(188,'Ba',True),
                    (188,'Bm',True),(188,'Br',True),(189,'9/289',True)]:
        B=(env['budget'] if cap else c)['special'][b] if b[0]=='B'else Q(b)
        desc,costs,use=env['select'](N,B,cap,True)
        doc=use(p,q)
        m=getattr(use,'radicand',0)
        raw=enc(doc)
        assert costs[1]==B and c['early'](doc)
        def verify(x,first=p,second=q,width=N,square=m):
            return rad['verify'](x,first,second,width,square)
        assert verify(raw)
        print('PASS intact',N,b,desc,m,sha256(raw).hexdigest())
        expect(b+' wrong field',lambda:verify(raw,square=0 if m else 4))
        expect(b+' wrong first profile',lambda:verify(raw,first=sec['vector'](w)))
        expect(b+' wrong second profile',lambda:verify(raw,second=sec['vector'](r)))
        expect(b+' wrong width',lambda:verify(raw,width=N-1))
        expect(b+' duplicate key',lambda:verify(b'{"k":5,'+raw[1:]))
        for part in ('next_read','read','skip'):
            altered=enc(transfer(doc,part))
            assert altered!=raw
            expect(b+' same-mass change in '+part,lambda:verify(altered))
        assert enc(doc)==raw
    assert n==37+1+8*6
if __name__=='__main__':
    bad_cli()
    wrong_data()
    print('PASS',n,'negative controls including CLI and isolated law changes')
