"""Adversarial tests for audit.py. Each modified log gets a matching digest.
A check of the parsing and coverage, not an authentication scheme for logs.
"""
from pathlib import Path
import runpy,re,sys,zipfile

HERE=Path(__file__).resolve().parent
BASE=HERE.parent

def test(key,src,header,audit,driver,data,strict,z,folder=HERE):
    def edit(x,y):
        assert x in src,x
        return src.replace(x,y,1)
    def validation(s,h,payload=data):
        audit['receipt'](h,key,s,payload,folder)
        return audit['validate'](s,key,driver,payload,strict,z)
    validation(src,header)
    tests={
        'duplicate': edit('CHECKED ReadStart.lean ','CHECKED ReadSuffix.lean '),
        'missing': edit('CHECKED WideInterval.lean ','UNCHECKED WideInterval.lean '),
        'source': edit('JOINT source SinglePrice.lean ','JOINT source SinglePrice.lean 0'),
        'label': edit('JOINT begin demo','JOINT begin local'),
        'early': edit('JOINT end local 83','JOINT end local 82'),
        'omitted quote': edit("'Draws.Recorded.quote50000' depends","'Draws.Recorded.q' depends"),
        'kernel': edit("'Draws.Recorded.refuse50000' depends on axioms: [propext, Quot.sound]",
                       "'Draws.Recorded.refuse50000' depends on axioms: [propext, Other]"),
        'negative-control': edit("'Draws.Recorded.refuse50000'","'Draws.Recorded.quote50000'"),
        'weakened': edit("'Draws.Recorded.equality_iff'","'Draws.Recorded.equality_if'"),
        'late error': src+'error: failed kernel validation\n',
        'missing original certificate':edit('CHECKED kernel/T50000_10/Data.lean ','SKIPPED kernel/T50000_10/Data.lean '),
        'reloaded result': 'RELOAD proof.olean\n'+src,
    }
    if key=='complete1':
        tests.update({
            'earlier version':edit('THEOREM CF6753.PrivateCoin.spectrum15','THEOREM CF6753.PrivateCoin.omitted'),
            'missing table':edit('CHECKED kernel/T32000_10/Result.lean ','SKIPPED kernel/T32000_10/Result.lean '),
            'no concrete minimum':edit('from_minimum Sparse.Horizon.delta15','from_minimum placeholder'),
            'different quantifier':edit('def Draws.Joint.oneMachine : Prop :=\n∃ T ft r,',
                                        'def Draws.Joint.oneMachine : Prop :=\n∀ T ft r,'),
            'no checked amount':edit("'Draws.Recorded.checked'","'Draws.Recorded.unchecked'"),
            'missing final claim':edit("'Draws.Recorded.wider15'","'Draws.Recorded.reserve15'"),
            'wrong attachment':edit('interval reserve15','interval provisional'),
            'wrong end':edit('JOINT end concrete 3','JOINT end concrete 2'),
        })
    digest=lambda t:audit['sha'](t.encode('utf-8'))
    for label,record in tests.items():
        new=header.replace(digest(src),digest(record))
        assert new!=header
        try: validation(record,new)
        except ValueError: print('REJECT',key,label)
        else: raise RuntimeError(label)
    name='tests/Positive50000.lean'
    changed=dict(data)
    changed[name]=changed[name].replace(b'2501590405286887111584',b'2501590405286887111585',1)
    assert changed!=data and len(changed[name])==len(data[name])
    try: validation(src,header,changed)
    except ValueError: print('REJECT',key,'one digit in the witness source')
    else: raise RuntimeError('input substitution')
    more=0
    if key=='trial4':
        for label,from_,to in [('relative path','ten relative paths','one relative path'),
                               ('launcher','launch.py b18','launch.py c18'),
                               ('wrong library closure','Mathlib 678','Mathlib 679')]:
            edited=header.replace(from_,to)
            assert edited!=header
            try:validation(src,edited)
            except ValueError:print('REJECT',key,label)
            else:raise RuntimeError('changed closure evidence '+label)
            more+=1
    print('PASS',key,len(tests)+1+more,'mutations')

def run():
    audit=runpy.run_path(str(HERE/'audit.py'))
    driver=runpy.run_path(str(HERE/'run.py'))
    strict=runpy.run_path(str(BASE/'evidence/strict_q.py'))
    data=driver['inputs']()
    with zipfile.ZipFile(driver['ZIP']) as z:
        for key in audit['ROSTER']:
            src=(BASE/'evidence'/('joint-'+key+'.log')).read_text(encoding='utf-8')
            header=(BASE/'evidence'/('joint-'+key+'-receipt.log')).read_text(encoding='utf-8')
            test(key,src,header,audit,driver,data,strict,z)
if __name__=='__main__':
    if not __debug__ or len(sys.argv)!=1:
        raise SystemExit('Use python3 -IBS joint/adverse.py.')
    run()
