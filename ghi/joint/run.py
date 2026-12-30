"""Compose the personal results with the seven proofs of the pinned EF edition.

Use check.sh, not this file, from a matching Lean/Mathlib environment.
This adds source inputs to the stock EF frontend. It neither edits the
EF files nor loads generated proofs from saved olean files.
"""
from pathlib import Path
import hashlib
import json
import os
import re
import runpy
import subprocess as sp
import sys
import zipfile

HERE=Path(__file__).resolve().parent
BASE=HERE.parent
ZIP=BASE/'EF/upload/private-weights-lean.zip'
EF='85f66e3e25d60d1b2b7026c3778345ad1e42c5daebd85fdaef629ce6b827ff9b'
PRE=['Draws.Joint.'+s for s in ('simultaneously','from_minimum')]
POST=['Draws.Joint.'+s for s in ('proved','simultaneous_policy','maximum_savings',
     'raw_reads','maximum_quadratic','best_product_transfer','exact_trade')]


NAMES='''interval combined read_push last_push separates starts from_suffix unpack available
initial follow cash travel total quote_frame reserved decoded extract larger expanded all_choices
concentrated equality_iff quote50000 refuse50000 checked50000'''.split()
FACTS={
    'tests/Interface.lean':PRE,
    'tests/Joint.lean':POST,
    'tests/Positive50000.lean':['Draws.Recorded.'+n for n in NAMES],
    'tests/Checked32000.lean':['Draws.Recorded.quote32000','Draws.Recorded.checked'],
    'tests/Wider.lean':['Draws.Recorded.'+n for n in ('seven','reserve15','wider15')],
}


def phase(k):
    if k=='tests/Positive50000.lean':
        return 'demo'
    return 'concrete' if k in ('tests/Joint.lean','tests/Checked32000.lean','tests/Wider.lean') else 'local'


def need(value,*message):
    if not value:
        raise ValueError(message)


def sha(body):
    return hashlib.sha256(body).hexdigest()


def unzip(dest):
    with ZIP.open('rb') as f:
        need(hashlib.file_digest(f,'sha256').hexdigest()==EF,'ZIP hash')
    dest.mkdir()
    with zipfile.ZipFile(ZIP) as z:
        need(z.testzip() is None and len(z.namelist())==len(set(z.namelist()))==214,'ZIP')
        z.extractall(dest)
    print('JOINT base',EF,flush=True)


def inputs():
    data={}
    for folder,wrapper in [('fullread','CylinderReview.lean'),('surjections','ConditionalReview.lean')]:
        src,_=runpy.run_path(str(BASE/folder/'replay.py'))['sources']()
        need(next(reversed(src))==wrapper,'report')
        del src[wrapper]
        with zipfile.ZipFile(ZIP) as z:
            common={k for k in src if k in z.namelist()}
            need(len(common)==31 and all(z.read(k)==src[k] for k in common),'common sources')
        for k,raw in src.items():
            if k not in common:
                need(data.setdefault(k,raw)==raw,'collision',k)
    for k in ('Moments.lean','WordAudit.lean'):
        data[k]=(BASE/'audit'/k).read_bytes()
    for name in ('Recorded','ReadStart','ReadSuffix','FrameWitness','TableResidual','WideInterval','SinglePrice'):
        k=name+'.lean'
        need(k not in data,k)
        data[k]=(HERE/k).read_bytes()
    for k in FACTS:
        data[k]=(HERE/Path(k).name).read_bytes()
    need(len(data)==87,len(data))
    for k,b in data.items():
        need(b.startswith(b'import ') and not re.search(rb'\b(axiom|admit|sorry|unsafe|native_decide)\b',b),k)
    # No compiled implementation is used by these mathematical definitions.
    # Avoid Lean compiler specializations (emitted as axiomInfo) in the strict
    # source reader. Only the private declarations get this modifier.
    def logic(src):
        out=re.sub(rb'^(private )?(def|abbrev) ',rb'\1noncomputable \2 ',src,flags=re.M)
        need(re.sub(rb'^(private )?noncomputable (def|abbrev) ',rb'\1\2 ',out,flags=re.M)
             ==re.sub(rb'^(private )?noncomputable (def|abbrev) ',rb'\1\2 ',src,flags=re.M),'logic')
        return out
    return {k:logic(b) for k,b in data.items()}


def stage():
    data=inputs()
    with zipfile.ZipFile(ZIP) as z:
        need(all(Path(k).read_bytes()==z.read(k) for k in z.namelist()),'changed base')
    for k,b in data.items():
        with Path(k).open('xb') as f:
            f.write(b)
    return data


def block(base,p,data,title):
    batch,expected=base['batch'],base['expected']
    print('JOINT begin',title,flush=True)
    total=0
    for k,b in data.items():
        if phase(k)!=title:
            continue
        need(Path(k).read_bytes()==b,'source',k)
        print('JOINT source',k,sha(b),flush=True)
        facts=batch(p,[Path(k)])
        exact=k not in ('tests/Positive50000.lean','tests/Checked32000.lean')
        expected(facts,FACTS.get(k,[]),exact=exact)
        need([name for name,_ in facts]==FACTS.get(k,[]),'report order',k)
        for name,group in facts:
            need(set(group.split(', '))<=base['AXIOMS'],'unexpected dependency',name,group)
        total+=1
    print('JOINT end',title,total,flush=True)


def check_all(smoke,data):
    # The unmodified case, batch and expected functions consume the same
    # artifacts as the plain replay. We change only the sequence of inputs.
    base=runpy.run_path('replay.py')
    cases=base['CASES']
    batch,expected=base['batch'],base['expected']
    workers=int(os.getenv('JOBS','4'))
    need(1<=workers<=32 and base['VERIFY_CONCRETE']=='1','JOBS or CHECK_CONCRETE')
    need(not Path('kernel').exists() and not Path('export').exists(),'fresh extraction')
    base['concrete'].compile_check()
    base['concrete'].sizes()
    ref=json.loads(Path('reference/counts.json').read_text())
    for c in cases:
        need(base['counts'](c)==ref[c],'case counts',c)
    cmd=['lean','--exitOnPanic','-t0',f'-j{workers}','-s65536','--run','Replay.lean',str(workers)]
    with sp.Popen(cmd,stdin=sp.PIPE,stdout=sp.PIPE,text=True) as p:
        try:
            block(base,p,data,'local')
            total=base['case'](p,cases[0])
            checks=batch(p,[Path('tests/Mutations15.lean')])
            expected(checks,['CF6753.Sparse.T50000_10.Mutations.'+s for s in
                             ('scale','wrongHistogram','target','composition','code')],exact=False)
            facts=batch(p,[Path('LayerIn.lean')])
            expected(facts,['CF6753.Sparse.T50000_10.layer'])
            block(base,p,data,'demo')
            if not smoke:
                for c in cases[1:]:
                    total+=base['case'](p,c)
                for f in ('proofs/Through15.lean','FinalAudit.lean'):
                    facts=batch(p,[Path(f)])
                    expected(facts,['CF6753.Sparse.Horizon.'+s for s in base['ENDPOINTS']])
                facts=batch(p,[Path('Bias15.lean')])
                expected(facts,['CF6753.PrivateCoin.'+s for s in ('spread15','strict15',
                    'all_biases','region15','projection15','hidden15','both15','exact_both',
                    'full_class','traces15','joint15','exact_triple','spectrum15','open_top15',
                    'open_bottom15')])
                block(base,p,data,'concrete')
            p.stdin.write('SMOKE\n' if smoke else 'FINISH\n')
            p.stdin.close()
            end=p.stdout.read()
            need(p.wait()==0 and end.strip()==('PASS smoke only' if smoke else 'PASS strict replay'),end)
        finally:
            if p.poll() is None:
                p.terminate()
    need(total==(165 if smoke else 10526),total)
    with zipfile.ZipFile(ZIP) as z:
        need(all(Path(k).read_bytes()==z.read(k) for k in z.namelist()),'base after run')
    need(all(Path(k).read_bytes()==b for k,b in data.items()),'extra inputs after run')
    base['note']('PASS smoke only' if smoke else 'PASS all seven and final endpoints','certificate modules',total)


if __name__=='__main__':
    need(__debug__ and sys.version_info>=(3,11),'CPython 3.11+ with assertions enabled')
    if len(sys.argv)==3 and sys.argv[1]=='extract':
        unzip(Path(sys.argv[2]))
    else:
        need(sys.argv[1:] in (['full'],['smoke']),'use check.sh')
        check_all(sys.argv[1]=='smoke',stage())
