"""Reproduce the exact published E/F ZIP using seven U8 inputs and a small remainder.
CPython 3.11+, standard library including lzma, assertions enabled.
Use on the pinned research data only. No installation or writes on --check.
"""
from pathlib import Path
import argparse,hashlib,io,json,struct,sys,zipfile
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import resolved,replay
from shared import PIN,need,digest
TABLE=(HERE/'u8.json').read_bytes()
need(digest(TABLE)=='0526bf1e885c892af5996e3999538604cd772382047a7ad72c80326469b874fb','U8 index')
ROSTER=json.loads(TABLE)
REST='3fae9e42df96a556e19195be3f591cef51e10f853a03609343fa440e6b8f4efe'
need(len(ROSTER)==7 and sorted(ROSTER)==sorted(PIN) and
     sum(v[0] for v in ROSTER.values())==72930506,'roster')
LENGTH=75887973


def stamp(raw):
    need(len(raw)==LENGTH and digest(raw)==replay.EF_SHA,'E/F ZIP identity')
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        names=z.namelist()
        need(len(set(names))==len(names)==214 and z.testzip() is None,'E/F inventory')
        for f in ('d15v3.py','transport.json'):
            need(z.read('codec/'+f)==(HERE/f).read_bytes(),'decoder or manifest',f)
        for k in ROSTER:
            f=z.getinfo('codec/data/'+k+'.d15v3')
            offset=f.header_offset+30+sum(struct.unpack_from('<HH',raw,f.header_offset+26))
            size,h=PIN[k]['packed']
            need(f.compress_type==zipfile.ZIP_STORED and f.file_size==f.compress_size==size
                 and f.flag_bits==0 and ROSTER[k][2]==offset and
                 digest(raw[offset:offset+size])==h,'stored extent',k)


def remainder(blob):
    need(len(blob)==1263329 and digest(blob)==REST,'archive remainder')
    return blob


def read_checked(p,size,h):
    need(not p.is_symlink() and p.is_file() and p.stat().st_size==size,'size or name',p.name)
    raw=p.read_bytes()
    need(digest(raw)==h,'SHA-256',p.name)
    return raw


def write_once(path,raw):
    with path.open('xb') as f:f.write(raw)
    need(path.read_bytes()==raw,'written data differ',path.name)


def encode(raw,folder):
    stamp(raw)
    need(not folder.exists() and not folder.is_symlink(),'choose a new directory')
    folder.mkdir()
    rest=bytearray()
    last=0
    for k,(length,h,start) in sorted(ROSTER.items()):
        n,_=PIN[k]['packed']
        need(start>=last,'overlap')
        rest+=raw[last:start]
        last=start+n
        v3=raw[start:last]
        data,stats=resolved.convert(v3,k,True,True)
        need([len(data),digest(data)]==[length,h],'U8',k)
        write_once(folder/(k+'.d15u8'),data)
        print('U8',k,len(data),digest(data),flush=True)
    rest+=raw[last:]
    write_once(folder/'other.bin',remainder(rest))
    print('PASS 72930506 U8 bytes and 1263329 remainder bytes')


def restore(folder,output=None,original=None):
    if output is not None:
        need(not output.exists() and not output.is_symlink() and output.parent.is_dir(),
             'choose a new file under an existing directory')
    need(folder.is_dir() and not folder.is_symlink(),'U8 directory required')
    rest=io.BytesIO(read_checked(folder/'other.bin',1263329,REST))
    whole=io.BytesIO()
    for k,(length,h,start) in sorted(ROSTER.items()):
        need(whole.tell()<=start,'overlap')
        whole.write(rest.read(start-whole.tell()))
        need(whole.tell()==start,'offset')
        data=read_checked(folder/(k+'.d15u8'),length,h)
        v3,stats=resolved.convert(data,k,False,True)
        need([len(v3),digest(v3)]==PIN[k]['packed'],'witness',k)
        whole.write(v3)
        print('V3',k,len(v3),digest(v3),flush=True)
    whole.write(rest.read())
    raw=whole.getvalue()
    stamp(raw)
    if original is not None:
        need(read_checked(original,LENGTH,replay.EF_SHA)==raw,'comparison')
        print('IDENTICAL 75887973 bytes compared with original file')
    if output is not None:write_once(output,raw)
    print('PASS archive',len(raw),'bytes, 214 members, SHA256',digest(raw))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    mode=p.add_mutually_exclusive_group(required=True)
    mode.add_argument('--check',action='store_true',help='restore and verify only in memory')
    mode.add_argument('--restore',type=Path,metavar='NEW-FILE',help='also save the original E/F ZIP')
    mode.add_argument('--pack',type=Path,metavar='NEW-DIR',help='encode the original E/F ZIP')
    p.add_argument('--data',type=Path,help='directory with seven U8 files and other.bin')
    p.add_argument('--zip',type=Path,help='source for --pack or optional reference for byte comparison')
    args=p.parse_args()
    if args.pack is not None:
        if args.data is not None:p.error('--pack does not take --data')
        encode(read_checked(args.zip or replay.FULL,LENGTH,replay.EF_SHA),args.pack)
    else:
        restore(args.data or HERE/'u8',args.restore,args.zip)

