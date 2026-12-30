"""Validate the saved records. This is separate from fresh replay and proof checking."""
from pathlib import Path
from collections import Counter
import runpy,re,sys,json,hashlib,zipfile

HERE=Path(__file__).resolve().parent
BASE=HERE.parent
E=BASE/'evidence'
EF=BASE/'EF/upload/private-weights-lean.zip'
ORDER=('50000','11111','41000','32000','21110','31100','22100')
if not __debug__ or sys.version_info<(3,11):
    raise SystemExit('Use CPython 3.11+ with assertions enabled.')

def sha(b):return hashlib.sha256(b).hexdigest()

def hex64(s):return bool(re.fullmatch('[a-f0-9]{64}',s))

def integer(s):
    assert re.fullmatch('0|[1-9][0-9]*',s),s
    return int(s)

def record(k):return (E/('bits-'+k+'.log')).read_text(encoding='utf-8')

def data(body,k):
    obj=json.loads(body)
    assert all(type(v)==int and v>=0 for v in obj.values()),k
    assert json.dumps(obj,sort_keys=True,separators=(',',':'))==body,k
    return Counter(obj)

def read_line(line,key,k,extra=0):
    a,b,p,*rest=line.split()
    assert a==key and b==k and len(rest)==extra,(a,b,k)
    return data(p,k),rest

def last(lines):
    assert next(lines,None) is None,'unparsed entry'

def same(a,b,fields):
    for k in fields:
        assert a[k]==b[k],(k,a[k],b[k])

def block_lengths(bits,blocks,size):
    assert 0<=size*8-bits<=7*blocks,'rounding'
    assert size==0 if not blocks else size>=0

def bounds(b,l,h,e):
    assert 0<l<=h and e>=0 and (l-1).bit_length()+e==b==(h-1).bit_length()+e,'power of two'
    return l,h,e

def added(lines,kind,total):
    obj,_=read_line(next(lines),kind,'TOTAL')
    assert dict(obj)==dict(total),(kind,'incorrect totals')


def check_rows(pin,expected):
    a=iter(record('replay').splitlines())
    b=iter(record('rates').splitlines())
    depth=json.loads((HERE/'depths.json').read_bytes())
    assert set(depth)==set(ORDER)
    totals=Counter()
    rates=Counter()
    per={}
    for k in ORDER:
        versions=expected[k]
        logs={}
        for group in ('R4','B5','LIMIT','C6'):
            row,_=read_line(next(a),group,k)
            if group!='LIMIT':assert versions[group.lower()]['counts']==dict(row),group
            logs[group]=row
        orig,h=pin[k]['packed']
        length,csha=versions['c6']['file']
        assert next(a).split()==['MATCH',k,str(orig),str(length),csha,h]
        lim=logs['LIMIT'];totals.update(lim)
        r,tail=read_line(next(b),'RATE',k,1)
        assert hex64(tail[0]) and r['rows']==lim['rows']==logs['B5']['rows']==logs['R4']['new']
        assert r['cost']+r['saved']==r['input']==lim['offered']
        assert r['rows']==r['gain0']+r['gain1']+r['gain2']
        assert r['b5']==lim['bits']==logs['B5']['bits']==logs['C6']['uniform']
        assert lim['bits']==lim['single']+lim['double']
        assert lim['whole']==logs['R4']['bits']==logs['B5']['whole']
        assert r['bound']==lim['var'] and r['mask_meets']==lim['extra0']
        assert r['b5']+r['gain1']+2*r['gain2']==r['saved']<=r['bound']
        assert r['variance_meets']+r['window_meets']==len(depth[k])==r['rows']-r['mask_meets']
        assert not set(depth[k])-set('24689abcd')
        assert lim['rows']+lim['prior']==lim['interior']
        assert lim['prior']==logs['B5']['old']==logs['C6']['old']==logs['R4']['prior']
        assert lim['groups']==logs['C6']['blocks']
        same(lim,logs['C6'],('raw','rows','individual','improved','suffix'))
        block_lengths(lim['ordinal'],lim['groups'],lim['suffix'])
        assert lim['ordinal']<=lim['individual']<=lim['raw']-lim['bits']
        rates.update(r)
        per[k]=lim,r,logs['C6']
    added(a,'LIMIT',totals);added(b,'RATE',rates)
    assert next(a)=='PASS 7 V3 / C6 witnesses 74624644 72971589 bytes saved 1653055'
    assert next(a)=='PASS R4 72999086 B5 72996953 bytes and 319590 interior rows'
    assert next(b)=='PASS 305661 free rows, exact minimum 375627773 fixed tag bits'
    last(a);last(b)
    assert [totals[i] for i in ('low','variable','interior','pairs','whole','double','bits')]==[
        399254610,10890340,319590,224975257,13004473,1331,13021546]
    assert [totals[i] for i in ('raw','dummy','improved','individual','groups','ordinal','suffix')]==[
        25722182,18,79478,12583590,1197,12493588,1562217]
    assert [rates[i] for i in ('mask_meets','variance_meets','window_meets','gain0','gain1','gain2')]==[
        238364,16693,50604,287380,18192,89]
    assert [rates[i] for i in ('input','saved','bound','cost')]==[388667689,13039916,13090520,375627773]
    return per


def check_tags(pin,per):
    src=iter(record('tags').splitlines())
    for method,expected,size in (('T7',13039916,72994732),('U8',13559837,72930506)):
        total=Counter()
        lengths=0
        for k in ORDER:
            row,_=read_line(next(src),method,k)
            tot,rate,prev=per[k]
            same(row,rate,('b5','rows','input'))
            same(row,prev,('old','initial','read','skip','forced'))
            assert row['removed']-row['rankBits']==row['saved']<=row['input']
            block_lengths(row['rankBits'],row['blocks'],row['bytes'])
            assert row['high']<=row['rows']
            if method=='T7':
                assert row['saved']==rate['saved']==row['b5']+row['extra']
                assert row['high']==rate['gain1']+rate['gain2']
            head,case,s,dig,original=next(src).split()
            assert (head,case,original)==('RESTORED',k,pin[k]['packed'][1]) and hex64(dig)
            assert 0<integer(s)<=pin[k]['packed'][0]
            lengths+=integer(s)
            total.update(row)
        added(src,method,total)
        assert total['saved']==expected and total['high']==(18281 if method=='T7' else 305597)
        assert total['blocks']==(190 if method=='T7' else 1928)
        assert lengths==size and next(src)==f'PASS {method} {size}'
    last(src)


def transport(pin,z):
    idx=json.loads((HERE/'u8.json').read_bytes())
    assert set(idx)==set(pin) and sum(v[0] for v in idx.values())==72930506
    enc=record('U8encode').splitlines()
    assert enc==[f'U8 {k} {idx[k][0]} {idx[k][1]}' for k in sorted(pin)]+[
        'PASS 72930506 U8 bytes and 1263329 remainder bytes']
    ref=[f'V3 {k} {pin[k]["packed"][0]} {pin[k]["packed"][1]}' for k in sorted(pin)]
    full='PASS archive 75887973 bytes, 214 members, SHA256 85f66e3e25d60d1b2b7026c3778345ad1e42c5daebd85fdaef629ce6b827ff9b'
    assert record('U8restore').splitlines()==['Python 3.11.14']+ref+[full,
        'PASS extracted U8 transport restored an identical E/F ZIP']
    assert record('U8check').splitlines()==['Python 3.14.4']+ref+[
        'IDENTICAL 75887973 bytes compared with original file',full]
    info=record('U8package').splitlines()
    assert info[0]=='PASS U8 package 29 files 74230898 bytes 3a8c585e37d31f2940a5dc464f82594aa9efefcffa410cd17a35b97d62ed3d3c'
    assert len(set(info[1:]))==len(info)-1==28 and all(f.endswith(': OK') for f in info[1:])
    for k in pin:
        assert 'u8/'+k+'.d15u8: OK' in info
        assert 'RESTORED '+k+' '+str(idx[k][0])+' '+idx[k][1]+' '+pin[k]['packed'][1] in record('tags').splitlines()
    if z is not None:
        import struct
        if z.filename is not None:
            raw=Path(z.filename).read_bytes()
        else:
            assert hasattr(z.fp,'getvalue')
            raw=z.fp.getvalue()
        end=0
        parts=[]
        for k in sorted(pin):
            start=idx[k][2]
            w=z.getinfo('codec/data/'+k+'.d15v3')
            assert start>=end and w.flag_bits==0 and w.compress_type==zipfile.ZIP_STORED
            assert w.file_size==pin[k]['packed'][0]==w.compress_size
            assert start==w.header_offset+30+sum(struct.unpack_from('<HH',raw,w.header_offset+26))
            parts.append(raw[end:start])
            end=start+w.file_size
            assert sha(raw[start:end])==pin[k]['packed'][1]
        rest=b''.join(parts+[raw[end:]])
        assert len(rest)==1263329 and sha(rest)=='3fae9e42df96a556e19195be3f591cef51e10f853a03609343fa440e6b8f4efe'
    web=record('browser').splitlines()
    assert web[:2]==['Chrome 160.0.8195.45','PASS 49152 masks with scope and point, 384 optima']
    assert web[2:]==[f'PASS {side} 128 selected rows, keyboard, errors 0 network 0' for side in (
        '1050 ru light','390 en dark','320 ru light','720 en light','832 ru dark')]
    print('PASS U8 packet identities, saved checks of the E/F archive on CPython 3.11 and 3.14, five browser views')


def check_j9(pin,per,ind,logs):
    a=iter(logs['cells'].splitlines())
    b=iter(logs['enclose'].splitlines())
    c=iter(logs['per-row'].splitlines())
    total=Counter(); paired=Counter()
    assert sha((HERE/'j9.json').read_bytes())=='eab8d43e87d8147554cb70977261b5c3f4d10350ead19c604c3f18dd73012d78'
    assert set(ind)==set(ORDER)
    for k in ORDER:
        row,_=read_line(next(a),'J9',k)
        assert next(a).split()==['IDENTICAL',k,ind[k]['file'][1],pin[k]['packed'][1],ind[k]['product']]
        assert row['bytes']==ind[k]['file'][0]==pin[k]['packed'][0]-row['header']-row['lowBytes']+row['suffix']
        assert (row['joint']+7)//8==row['suffix']
        assert row['joint']<=row['fixedFree']+row['fixedPrior']
        assert row['fixedFree']<=row['freeInput'] and row['fixedPrior']<=row['priorInput']
        lim,rate,prev=per[k]
        assert row['freeInput']==rate['input'] and row['freeInput']+row['priorInput']==lim['low']
        assert row['free']==lim['rows'] and row['prior']==lim['prior']
        same(row,prev,('initial','read','skip','forced'))
        assert row['free']+row['prior']==sum(row[j] for j in ('initial','read','skip','forced'))
        h,case,*v,dg=next(b).split()
        assert h=='BOUNDS' and case==k and hex64(dg)
        n,prior,fallback,cf,cp,cost,l,u,e=map(integer,v)
        assert (n,prior,cf,cp,cost)==(lim['interior'],lim['prior'],row['fixedFree'],row['fixedPrior'],row['joint'])
        bounds(cost,l,u,e)
        checked,tail=read_line(next(c),'PAIRED',k,2)
        same(row,checked,('free','prior','fixedFree','fixedPrior'))
        assert tail[0]==ind[k]['product'] and hex64(tail[1])
        assert checked['components']==row['free'] and checked['exact']==fallback<=n
        paired.update(checked);total.update(row)
    added(c,'PAIRED',paired)
    assert next(c)=='PASS 319590 labelled intervals, ranks and row shapes incl 23535 exact fallbacks'
    last(c)
    assert paired['exact']==23535
    h,cap,bytes_all,full,lo,hi,ex=next(a).split()
    assert h=='PRODUCT' and full=='a7b63428343191ced143e0b13203a62f20a72a5da3ad02c49b16fe48a9c970d7'
    bits=integer(cap);size=integer(bytes_all)
    L,H,X=bounds(bits,integer(lo),integer(hi),integer(ex))
    assert bits==385682398 and size==(bits+7)//8
    tail=next(b).split()
    assert tail[:5]==['PASS','directed','product','interval','319590'] and integer(tail[5])==bits
    l,h,e=bounds(bits,*map(integer,tail[6:]))
    assert 1<<159<l<h<1<<160 and e==385682238
    shift=min(e,X)
    assert (l<<(e-shift))<=(L<<(X-shift))<=(H<<(X-shift))<=(h<<(e-shift)),'intervals'
    last(b)
    added(a,'J9',total)
    assert next(a)=='PASS 7 full indices, 319590 independent rows, both directions, 13929 prior sums checked'
    last(a)
    assert [total[i] for i in ('fixedFree','fixedPrior','lowBytes','header','suffix','bytes')]==[
        375224004,10584793,49906829,13,48210303,72928105]
    assert total['joint']==bits+4 and total['suffix']==size+3
    assert total['free']==305661 and total['prior']==13929
    assert [total[i] for i in ('initial','read','skip','forced')]==[930,243233,54409,21018]


def facts(pin,ind):
    log=record('lean')
    reader=runpy.run_path(str(HERE/'runlean.py'))
    assert log.startswith('Lean (version 4.19.0, arm64-apple-darwin23.6.0, commit 6caaee842e94,')
    assert log.endswith('VERIFIED 7 modules, 88 local theorem dependencies\n')
    assert not re.search(r'(?i)error:|failed:|sorryAx|ofReduceBool|ofReduceNat|uncaught|panic',log)
    audit='\n'.join(l for l in log.splitlines() if l.startswith(('TERM ','PASS ')))
    reader['check_log'](audit)
    for malformed in (audit.replace('TERM HistogramIndex.size ','TERM HistogramIndex.size2 '),
                      audit.replace('#[propext,','#[sorryAx,',1),audit.replace('trust=0','trust=1',1)):
        try:reader['check_log'](malformed)
        except ValueError:pass
        else:raise AssertionError('missing negative control on the Lean report')
    assert record('ranks').splitlines()==[
        'PASS 6 boxes, 5192 explicit tags with their sums',
        'PASS 512 words, 7-bit arbitrary tags vs 8 visible bits under projection']
    assert record('independent').splitlines()==[
        '50000 prior 2065 inputBits 877108 separateBits 876713 jointBits 876512 bytes 266023',
        'SHA256 V3 '+pin['50000']['packed'][1],'SHA256 product '+ind['50000']['product'],
        'SHA256 J9 '+ind['50000']['file'][1],'IDENTICAL 50000.d15j9',
        'PASS 50000 independent Python reconstruction']
    scope=record('scope')
    assert scope.count('PASS ')==2 and 'REJECT fractional window' in scope and '132 zero' in scope and '960 direct' in scope
    boundary=record('boundary')
    assert boundary.startswith('PASS two valid assignments with the same address') and 'REJECT incompatible local and global read totals' in boundary
    for name,n in [('native',13),('adverse',28)]:
        raw=record(name)
        rejected=[s for s in raw.splitlines() if s.startswith('REJECT ')]
        assert len(set(rejected))==len(rejected)==n and raw.endswith(f'PASS {n} adverse checks\n')
    assert '99 8010 47401\n' in record('native') and 'REJECT valid different index\n' in record('native')
    brute=record('brute')
    assert brute.count('PASS ')==10 and '4900 boxes, 132010 nonempty fibres and 192700 points' in brute
    assert 'all 262144 supports, 9 levels' in brute and '25317 decoding instances' in brute
    build=record('rebuild')
    prefix='conditional-codes'
    s=(HERE/(prefix+'.tex')).read_text(encoding='utf-8')
    assert r'\author{' not in s and s.count(r'\vectorFig{')==2
    assert 'Technical draft.' in s and r'pdfauthor={}' in s
    pdf=(HERE/(prefix+'.pdf')).read_bytes()
    assert f'PDF {prefix} {len(pdf)} {sha(pdf)}' in build.splitlines()
    assert build.startswith('Tectonic 0.17.0 ReportLab 4.4.10 SOURCE_DATE_EPOCH 1798588800\n')
    assert build.endswith('PASS byte-identical technical note\n')


def check_files(folder,ind):
    """Match the encoder output to the archived seven lengths and digests."""
    assert folder.is_dir(),('expected a J9 directory',folder)
    names={f.name for f in folder.iterdir() if f.name!='.DS_Store'}
    assert names=={k+'.d15j9' for k in ORDER},'J9 file list differs'
    for k in ORDER:
        f=folder/(k+'.d15j9')
        assert f.is_file() and not f.is_symlink(),('expected a regular file',k)
        size,digest=ind[k]['file']
        assert f.stat().st_size==size,('J9 length',k)
        with f.open('rb') as src:
            assert hashlib.file_digest(src,'sha256').hexdigest()==digest,('J9 digest',k)


def validate(z=None,data=None):
    if z is not None:
        for f in ('d15v3.py','transport.json'):
            assert (HERE/f).read_bytes()==z.read('codec/'+f),f
    pin=json.loads((HERE/'transport.json').read_bytes())
    expected=json.loads((HERE/'manifest.json').read_bytes())
    cond=json.loads((HERE/'conditional.json').read_bytes())
    ind=json.loads((HERE/'j9.json').read_bytes())
    assert set(ORDER)==set(pin)==set(expected)==set(cond)==set(ind)
    assert sum(o['frames'] for o in pin.values())==37
    for k in ORDER:
        expected[k]['c6']=cond[k]
        if z is not None:
            v=z.read('codec/data/'+k+'.d15v3')
            assert [len(v),sha(v)]==pin[k]['packed']
    assert sum(o['packed'][0] for o in pin.values())==74624644
    assert [sum(o[code]['file'][0] for o in expected.values()) for code in ('r4','b5','c6')]==[
        72999086,72996953,72971589]
    facts(pin,ind)
    per=check_rows(pin,expected)
    check_tags(pin,per)
    transport(pin,z)
    logs={name:record(name) for name in ('cells','enclose','per-row')}
    check_j9(pin,per,ind,logs)
    if data is None and (HERE/'j9').exists():data=HERE/'j9'
    if data is not None:check_files(data,ind)
    for key,bad in [('cells','385682398 48210300'),('enclose','319590 385682398'),
                    ('per-row','"exact":995'),('cells','"joint":876512'),('per-row','"components":12605')]:
        changed=logs[key].replace(bad,bad[:-1]+'9',1)
        assert logs[key]!=changed
        try:check_j9(pin,per,ind,{**logs,key:changed})
        except (ValueError,AssertionError):pass
        else:raise AssertionError('changed record accepted')
    print('PASS 88 theory records and 8 fresh negative controls on records')
    print('PASS 305661 free rows, 13039916 bits saved with separate fixed tags')
    print('PASS 319590 paired counts, 385682398 bits jointly, 385682402 bits in seven indices')
    print('PASS recorded V3 74624644 and J9 72928105 bytes, 7 identities, 41 negative codec controls')
    if z is not None:print('PASS archived V3 data and reader verified')
    if data is not None:print('PASS all seven physical J9 files match the recorded bytes and hashes')


if __name__=='__main__':
    if sys.argv[1:] and not (len(sys.argv)==3 and sys.argv[1]=='--data'):
        raise SystemExit('Use python3 -IBS bits/evidence.py [--data J9-DIRECTORY]')
    folder_arg=Path(sys.argv[2]) if len(sys.argv)==3 else None
    if EF.exists():
        with zipfile.ZipFile(EF) as z:validate(z,folder_arg)
    else:
        if folder_arg is None and not (HERE/'j9').is_dir():
            raise SystemExit('Neither the E/F archive nor the J9 directory is present.')
        validate(data=folder_arg)
    print('Only saved checks were audited. Run the separate proof and codec commands for a fresh replay.')

