"""Check personal Lean replay receipts. Does not execute Lean or authenticate logs."""
from pathlib import Path
import hashlib
import re
import runpy
import sys
import zipfile

HERE=Path(__file__).resolve().parent
BASE=HERE.parent
E=BASE/'evidence'
AX={'propext','Classical.choice','Quot.sound'}
TRAIL=re.compile(r"^'([^'\n]+)' depends on axioms: \[([^\]]*)\]$",re.M)
STAMP=r'\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d[+-]\d{4}'
TIME=r'\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d\+00:00 '
ROSTER={'trial3':('smoke',3),'trial4':('smoke',4),'complete1':('full',10)}
COUNT={'local':83,'demo':1,'concrete':3}
KERNEL={'Draws.Recorded.quote50000','Draws.Recorded.refuse50000','Draws.Recorded.quote32000'}


def need(ok,*detail):
    if not ok:
        raise ValueError(detail)


def sha(body):
    return hashlib.sha256(body).hexdigest()


def receipt(text,key,log,data,driver):
    mode,jobs=ROSTER[key]
    lines=text.splitlines()
    sparse=key=='trial4'
    if sparse:
        need(len(lines)==16,'receipt',key)
        need(lines[6]=='JOINT base 85f66e3e25d60d1b2b7026c3778345ad1e42c5daebd85fdaef629ce6b827ff9b'
             and lines[10]=='PASS ten relative paths, anchor preserves Mathlib lookup after changing directory',
             'library search paths',key)
        for i in (4,7,9,11):need(re.match(TIME,lines[i]),'closure timestamp',key)
        need(lines[4].split(' ',1)[1]=='launch.py '+sha((driver/'launch.py').read_bytes()),'launcher')
        need(lines[7].split(' ',1)[1]==
             "closure 19 2184 912 Mathlib 678 bits direct 8 extra ['Mathlib.Algebra.Order.Ring.Int', 'Mathlib.Data.Fintype.Pi']",
             'import coverage')
        need(lines[9].split(' ',1)[1]=='PASS reproduced closure 1bda89f200c386bf083e12927d66b827c18af9451e3bf77af069a21348fb2af9',
             'cache roots')
        need(lines[11].split(' ',1)[1]=='PASS all 88 bits theorems with only the published cache closure 465b182bd1be11fddc7461c475a9e778584e24ce5043a35fc8ddeb520de65062',
             'transport')
        lines=lines[:4]+[lines[5],lines[8]]+lines[12:]
    need(len(lines)==10,'receipt',key)
    for s in lines:
        need(re.match(TIME,s),'UTC stamp',key)
    payload=[s.split(' ',1)[1] for s in lines]
    need(re.fullmatch(f'{key} {mode} JOBS {jobs} macOS-[^ ]+ arm64 3[.]14[.]4',payload[0]),'host',key)
    for i in (1,8):
        need(re.fullmatch(r'allocated \d+',payload[i]) and 0<int(payload[i].split()[1])<20_000_000_000,'disk',key)
    for i,name in enumerate(('run.py','check.sh'),2):
        need(payload[i]==name+' '+sha((driver/name).read_bytes()),'driver',key,name)
    need(payload[4]==f'private input roster 87 sources {sum(map(len,data.values()))} bytes','source bytes',key)
    overrides=('952f40b91143848af5fdeeff30293ba03243cad4b113c76f2b475b1575bc45d4' if sparse
               else 'a04831d2d3bc5a41967a8c7ef96525aab533b20ddb374372c1713e6752422836')
    need(payload[5]=='overrides '+overrides,'Lake',key)
    cpu='cpu incl prep' if sparse else 'cpu'
    need(re.fullmatch(r'exit 0 seconds [0-9.]+ '+cpu+r' [0-9.]+ peak raw child rss [1-9]\d*',payload[6]),'exit',key)
    need(payload[7]=='log '+sha(log.encode('utf-8')),'log hash',key)
    need(payload[9]=='PASS input identity, unmodified EF, clean exit '+key,'terminal',key)


def examine(body,batch,driver,data):
    src=[k for k in data if driver['phase'](k)==batch]
    count=COUNT[batch]
    pieces=body.split('JOINT source ')
    need(len(src)==count==len(pieces)-1 and not pieces[0],'input roster size',batch)
    sizes={}
    for k,item in zip(src,pieces[1:]):
        first,second,rest=item.split('\n',2)
        need(first==k+' '+sha(data[k]),'source digest or order',k)
        need(re.fullmatch(STAMP+' start '+re.escape(k)+' 1',second),'start',k)
        m=re.fullmatch(r'([\s\S]*?)CHECKED '+re.escape(k)+r' constants=([1-9]\d*) time=([1-9]\d*)\nBATCH 1 imports=([1-9]\d*)\n',rest)
        need(m,'end',k)
        content,n,_,imports=m.groups()
        sizes[k]=(int(n),int(imports))
        need(0<int(imports) and not re.search(r'^(CHECKED|BATCH|THEOREM|JOINT|RELOAD) |^'+STAMP,content,re.M),'extra markers',k)
        facts=TRAIL.findall(content)
        if k.startswith('tests/'):
            need([name for name,_ in facts]==driver['FACTS'][k],'dependency report names',k)
            for name,group in facts:
                parts=group.split(', ')
                expected=AX-{'Classical.choice'} if name in KERNEL else AX
                need(len(parts)==len(expected) and set(parts)==expected,'dependencies',name)
            printed=TRAIL.sub('',content).strip()
            if k=='tests/Joint.lean':
                need('def Draws.Joint.oneMachine :' in printed and
                     'structure Draws.Joint.Results :' in printed and
                     'theorem Draws.Joint.proved : Results :=' in printed and
                     printed.endswith('from_minimum Sparse.Horizon.delta15') and
                     b'from_minimum CF6753.Sparse.Horizon.delta15' in data[k] and
                     '∃ T ft r,' in printed and
                     'r.exactThrough (boxLaw 5 5) 15' in printed and
                     'Minimax.worst (boxLaw 5 5) 15 r = 0' in printed and
                     sha(printed.encode('utf-8'))=='f507157fd8517f00c96a37547e566d350686e5ea195b428886916410026669cc',
                     'final term')
            elif k=='tests/Wider.lean':
                need('theorem Draws.Recorded.reserve15 : Available wide :=' in printed and
                     'theorem Draws.Recorded.wider15' in printed and
                     'expanded seven (checked T32000_10.w T32000_10.edgeCode T32000_10.coverhP T32000_10.coverhX)' in printed and
                     'interval reserve15' in printed and
                     sha(printed.encode('utf-8'))=='62c1450284a24d53d0bb20fd3c6f75541e89402ecb7f61a935267df9e8b83f9a',
                     'final attachment')
            else:
                need(not printed,'unexpected text',k)
        else:
            need(not content,'unexpected text',k)
    return sizes


def validate(log,key,driver,data,strict,z):
    smoke=ROSTER[key][0]=='smoke'
    need(log.splitlines().count('JOINT base '+driver['EF'])==1,'release')
    need(log.splitlines().count('PASS 213 input files')==1,'inputs')
    need(not re.search(r'Traceback |uncaught exception|error:|failed:|PANIC|sorryAx|ofReduceBool|ofReduceNat',log),'errors')
    sizes={}
    for label,count in COUNT.items():
        if label=='concrete' and smoke:continue
        start='JOINT begin '+label+'\n'
        end='JOINT end '+label+' '+str(count)+'\n'
        need(log.count(start)==log.count(end)==1,'block',label)
        left,body=log.split(start)
        body,right=body.split(end)
        if label=='local':
            need('PASS local theorem audit 151\n' in left and not re.search('^CHECKED ',left,re.M),'local order')
        elif label=='demo':
            need('CHECKED LayerIn.lean ' in left and len(re.findall('^CHECKED ',left,re.M))==167,'example order')
        else:
            need('CHECKED Bias15.lean ' in left and not re.search('^CHECKED ',right,re.M),'final order')
        sizes.update(examine(body,label,driver,data))
        log=left+right
    need(len(re.findall('^JOINT ',log,re.M))==1,'unattributed input')
    result=strict['audit'](log,smoke=smoke,concrete=True,kit=zipfile.Path(z))
    need(result['checked']==(167 if smoke else 10531) and len(sizes)==(84 if smoke else 87),'counts')
    return sizes,result


def run(partial=False):
    driver=runpy.run_path(str(HERE/'run.py'))
    strict=runpy.run_path(str(E/'strict_q.py'))
    need(sha(driver['ZIP'].read_bytes())==driver['EF'],'EF')
    data=driver['inputs']()
    reference=None
    with zipfile.ZipFile(driver['ZIP']) as z:
        for key in ROSTER:
            if partial and key!='trial3':
                continue
            raw=(E/('joint-'+key+'.log')).read_bytes().decode('utf-8')
            text=(E/('joint-'+key+'-receipt.log')).read_text(encoding='utf-8')
            receipt(text,key,raw,data,HERE)
            sizes,result=validate(raw,key,driver,data,strict,z)
            if reference is not None:
                need(all(sizes[k]==v for k,v in reference.items()),'cross-check of import and constant counts')
            reference=sizes
            print('PASS joint',key,'original checks',result['checked'],'local',len(sizes),
                  'combined',result['checked']+len(sizes),'additional reports',40 if key=='complete1' else 28)


if __name__=='__main__':
    if not __debug__ or len(sys.argv)!=1 or sys.version_info<(3,11):
        raise SystemExit('Use python3 -IBS joint/audit.py with CPython 3.11 or later.')
    run()
