"""Verify the frozen K10 packets, or reconstruct the complete published E/F ZIP.
CPython 3.11+ with lzma, assertions enabled. Use the specified research data only.
The optional J9 and V3 round trips operate on files, not on Lean policies.
"""
import argparse,io,json,sys,zipfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import portable as U
import ref10 as R
from portable import need,digest,read_checked,write_once
EF=U.replay.EF_SHA
TABLE=(HERE/'k10.json').read_bytes()
need(digest(TABLE)=='2be2c44439f22bf9e88e6c41556c03bb68621e8da8b2a91a8d2745521b10610f','K10 index')
need(digest((HERE/'ref10.py').read_bytes())=='63748c22f790d4f76b70e56ec964cac9cb01154fbfd9a6cb9f4bc3778459f4e7','transform')
INFO=json.loads(TABLE)
TOTAL={'J':70453655,'U':70456056,'V':72150194}
ORDER=sorted(U.ROSTER)
need(set(INFO)==set(TOTAL) and sum(U.PIN[k]['frames'] for k in ORDER)==37,'family')
for t,m in INFO.items():
    need(sorted(m)==ORDER and sum(x['after'][0] for x in m.values())==TOTAL[t] and
         sum(x['before'][0] for x in m.values())==TOTAL[t]+2474450 and
         sum(x['changed'] for x in m.values())==22,'case roster',t)
for k in ORDER:
    need(INFO['V'][k]['before']==U.PIN[k]['packed'] and INFO['U'][k]['before']==U.ROSTER[k][:2],
         'E/F and U8 ledger',k)


def one(raw,t,k,inverse):
    old,new=('after','before') if inverse else ('before','after')
    row=INFO[t][k]
    need([len(raw),digest(raw)]==row[old],'wrong input identity',t,k)
    out,count=R.convert(raw,k,t,U.PIN[k]['frames'],inverse)
    need(count==row['changed'],'unexpected number of changed XZ prefixes',t,k)
    need([len(out),digest(out)]==row[new],'wrong output identity, check liblzma compatibility',t,k)
    return out


def packets(t,k):
    return k+'.d15k10'+t.lower()


def folder(path):
    need(path.is_dir() and not path.is_symlink(),'ordinary directory required',path)


def fresh(path):
    need(path.parent.is_dir() and not path.exists() and not path.is_symlink(),
         'choose an unused name in an existing directory',path)


def stored(root,t,k):
    return read_checked(root/packets(t,k),*INFO[t][k]['after'])


def save_set(output,data):
    if output is None:return
    fresh(output)
    output.mkdir()
    for name,value in sorted(data.items()):write_once(output/name,value)
    print('WROTE',len(data),'files to',output)


def original(path):
    raw=read_checked(path,U.LENGTH,EF)
    U.stamp(raw)
    return raw


def restore(root,output=None,reference=None):
    if output is not None:fresh(output)
    folder(root)
    rest=io.BytesIO(read_checked(root/'other.bin',1263329,U.REST))
    buf=io.BytesIO()
    for k in ORDER:
        start=U.ROSTER[k][2]
        need(buf.tell()<=start,'overlap')
        buf.write(rest.read(start-buf.tell()))
        need(buf.tell()==start,'offset')
        u8=one(stored(root,'U',k),'U',k,True)
        v3,_=U.resolved.convert(u8,k,False,True)
        need([len(v3),digest(v3)]==U.PIN[k]['packed'],'V3',k)
        buf.write(v3)
        print('V3',k,len(v3),digest(v3),flush=True)
    buf.write(rest.read())
    raw=buf.getvalue()
    U.stamp(raw)
    if reference is not None:
        need(original(reference)==raw,'comparison')
        print('IDENTICAL all 75887973 bytes compared directly with original file')
    if output is not None:
        write_once(output,raw)
        print('WROTE',output)
    print('PASS archive',len(raw),'bytes, 214 members, SHA256',digest(raw))


def encode(path,output=None,reference=None):
    if output is not None:fresh(output)
    if reference is not None:folder(reference)
    raw=original(path)
    rest=bytearray()
    last=0
    data={}
    for k in ORDER:
        start=U.ROSTER[k][2]
        need(last<=start,'overlap')
        rest+=raw[last:start]
        last=start+U.PIN[k]['packed'][0]
        u8,_=U.resolved.convert(raw[start:last],k,True,True)
        pkt=one(u8,'U',k,False)
        need(one(pkt,'U',k,True)==u8,'U8 comparison',k)
        if reference is not None:need(stored(reference,'U',k)==pkt,'K10U comparison',k)
        data[packets('U',k)]=pkt
        print('K10U',k,len(pkt),digest(pkt),flush=True)
    rest+=raw[last:]
    data['other.bin']=U.remainder(bytes(rest))
    if reference is not None:
        need(read_checked(reference/'other.bin',1263329,U.REST)==rest,'remainder comparison')
    save_set(output,data)
    print('PASS 70456056 K10U bytes plus 1263329 archive remainder bytes')


def audit(path,t,output=None,reference=None):
    need(t in ('J','V'),'audit mode')
    if output is not None:fresh(output)
    if reference is not None:folder(reference)
    if t=='V':
        with zipfile.ZipFile(io.BytesIO(original(path))) as z:
            inputs={k:z.read('codec/data/'+k+'.d15v3') for k in ORDER}
    else:
        folder(path)
        inputs={k:read_checked(path/(k+'.d15j9'),*INFO['J'][k]['before']) for k in ORDER}
    data={}
    for k in ORDER:
        raw=inputs[k]
        pkt=one(raw,t,k,False)
        if reference is not None:need(stored(reference,t,k)==pkt,'packet comparison',t,k)
        need(one(pkt,t,k,True)==raw,'round trip',t,k)
        data[packets(t,k)]=pkt
        print('K10'+t,k,len(pkt),digest(pkt),flush=True)
    save_set(output,data)
    print('PASS K10'+t,TOTAL[t],'bytes, seven exact round trips')


def recover_j9(path,output=None,reference=None):
    if output is not None:fresh(output)
    if reference is not None:folder(reference)
    folder(path)
    data={}
    for k in ORDER:
        pkt=stored(path,'J',k)
        raw=one(pkt,'J',k,True)
        name=k+'.d15j9'
        if reference is not None:
            need(read_checked(reference/name,*INFO['J'][k]['before'])==raw,'J9 comparison',k)
        data[name]=raw
        print('J9',k,len(raw),digest(raw),flush=True)
    save_set(output,data)
    print('PASS 72928105 bytes in seven J9 files')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    mode=p.add_mutually_exclusive_group(required=True)
    mode.add_argument('--check',action='store_true',help='restore E/F only in memory')
    mode.add_argument('--restore',type=Path,metavar='NEW-ZIP',help='restore and save E/F')
    mode.add_argument('--pack',type=Path,metavar='EF-ZIP',help='encode E/F as K10U and a remainder')
    mode.add_argument('--j9',type=Path,metavar='J9-DIR',help='round-trip seven J9 files through K10J')
    mode.add_argument('--unpack-j9',type=Path,metavar='K10J-DIR',help='restore all seven J9 files from K10J')
    mode.add_argument('--v3',type=Path,metavar='EF-ZIP',help='round-trip V3 through K10V')
    p.add_argument('--zip',type=Path,help='original E/F ZIP for direct comparison on restore or check')
    p.add_argument('--data',type=Path,help='packet directory for check or restore, otherwise compare against this directory')
    p.add_argument('--save',type=Path,metavar='NEW-DIR',help='also save packets (or restored J9 with --unpack-j9)')
    a=p.parse_args()
    if a.check or a.restore is not None:
        if a.save is not None:p.error('--save requires --pack, --j9, --unpack-j9 or --v3')
        return restore(a.data or HERE/'ku',a.restore,a.zip)
    if a.zip is not None:p.error('--zip requires --check or --restore')
    if a.pack is not None:return encode(a.pack,a.save,a.data)
    if a.unpack_j9 is not None:return recover_j9(a.unpack_j9,a.save,a.data)
    if a.j9 is not None:return audit(a.j9,'J',a.save,a.data)
    return audit(a.v3,'V',a.save,a.data)


if __name__=='__main__':main()
