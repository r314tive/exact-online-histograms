"""Reproduce the two manuscripts' short finite calculations in a clean tree."""
from collections import Counter
from pathlib import Path
import hashlib
import json
import subprocess as sp
import sys

ROOT=Path(__file__).resolve().parent

def run(name,*options):
    print('CHECK',name,*options,flush=True)
    sp.run([sys.executable,'-IBS',name,*options],cwd=ROOT,check=True)

def read(name):
    return json.loads((ROOT/name).read_text(encoding='ascii'))

def inventory():
    data=read('codec/verified.json')
    xz=read('codec/transport.json')
    old=read('codec/q2.json')
    base={k.split('-')[1]:v for k,v in read('convert/reference.json').items()}
    assert set(data)==set(xz)==set(old)==set(base)
    assert sum(v['raw'][0] for v in xz.values())==4179673922
    assert sum(v['records'] for v in xz.values())==58170602
    assert sum(v['derived'] for v in xz.values())==4726107
    assert sum(v['frames'] for v in xz.values())==37
    for stage,total in ((base,90247279),(old,79111565),(data,74624644)):
        assert sum(v['packed'][0] for v in stage.values())==total
    expect={
        '50000':(2065,92869,21304,65750,266097),
        '41000':(19468,1625063,342744,1214877,3898338),
        '32000':(61488,6348553,1321382,4807373,11632632),
        '31100':(85094,10290397,2106262,7867515,19231011),
        '22100':(85036,11063768,2260002,8487318,21241477),
        '21110':(61438,8281907,1707685,6354560,16793082),
        '11111':(4997,507474,111605,381748,1562007)}
    assert expect.keys()==data.keys()
    rows=Counter()
    hist=Counter()
    for c,goal in expect.items():
        assert data[c]['packed']==xz[c]['packed'] and old[c]['packed']==xz[c]['q2']
        for field in ('raw','records','derived'):
            assert all(d[c][field]==data[c][field] for d in (base,old,xz))
        table=read('codec/counts/'+c+'.json')
        assert c==table['case']
        local=Counter()
        for u,v,r,m,k,f in table['signatures']:
            assert 0<u<=5 and 0<v<=m<=65 and r>=u+v-1 and f>=1
            assert (r==u+v-1)==(m==1)
            local.update(dict(repeated_active=f,repeated_orbits=r*f,repeated_seeds=v*f,
                              additional_constraints=(r-u-v+1)*f,repeated_expanded=5*m*f))
            if m>1:
                assert 1<=2*k<=m
                hist[k]+=f
        assert all(table['stats'][key]==n for key,n in local.items())
        row=tuple(local[key] for key in ('repeated_active','repeated_orbits','repeated_seeds',
                                        'additional_constraints'))+(data[c]['packed'][0],)
        assert row==goal,(c,row)
        print(c,*row)
        rows.update(table['stats'])
    assert hist=={1:319511,3:18,4:4}
    totals=(319590,319586,38210031,7870984,29179141,42537375,53,3667060)
    assert tuple(rows[k] for k in ('active_read_contexts','repeated_active','repeated_orbits',
        'repeated_seeds','additional_constraints','repeated_expanded',
        'forced_by_symmetry_and_row_sums','simple_entries'))==totals
    squares=read('codec/square-summary.json')
    counts=Counter()
    for c in expect:counts.update(squares[c]['counts'])
    assert counts==squares['summary']
    assert tuple(counts[k] for k in ('active','tied','subtract','other'))==(264875,100363,22,164490)
    print('PASS summary arithmetic. Run codec/audit_new.py and codec/squares.py to regenerate the inputs.')

if __name__=='__main__':
    if not __debug__ or len(sys.argv)!=1:
        raise SystemExit('usage: python3 -IBS check-notes.py')
    run('check-files.py')
    inventory()
    matrix=sp.check_output([sys.executable,'-IBS','Bounds/tight/matrix.py','15'],cwd=ROOT)
    assert matrix.splitlines()[0]==b'15 2002 1548'
    assert hashlib.sha256(matrix).hexdigest()=='b9370501c83cbc5a0d03abb7e8c7088d5a9dea5b48fad3eb30b721686c2fcc29'
    print('PASS ordered early test inputs',matrix.splitlines()[0].decode('ascii'),flush=True)
    for name in ('peaks','controllers','compact','directions','thresholds'):
        run('tests/notes/'+name+'.py')
    for name in ('quiet','events'):
        run('Bounds/'+name+'.py','--check')
    print('PASS manuscript calculations and finite controller tests')
