"""Write a self-contained offline copy from a verified directory of U8 packets.
Use python3 -IBS bits/pack_u8.py INPUT-DIR NEW-ZIP in the full research kit.
"""
from pathlib import Path
import hashlib,io,sys,zipfile
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import portable as U
PREFIX='CF6753-D15-offline/'
SOURCES=('portable resolved rates ranks cuts shared binary layers pair conditional packing replay d15v3').split()


def inputs(source):
    files={}
    for s in SOURCES:
        name=s+'.py'
        files[name]=(HERE/name).read_bytes()
    for name in ('manifest.json','transport.json','conditional.json','u8.json'):
        files[name]=(HERE/name).read_bytes()
    for name in ('MIT.txt','RIGHTS.md'):
        files[name]=(HERE.parent/name).read_bytes()
    files['README.ru.md']=(HERE/'PORTABLE.ru.md').read_bytes()
    for k,(n,sig,_) in U.ROSTER.items():
        name=k+'.d15u8'
        files['u8/'+name]=U.read_checked(source/name,n,sig)
    files['u8/other.bin']=U.read_checked(source/'other.bin',1263329,U.REST)
    files['SHA256SUMS']=''.join(U.digest(files[k])+'  '+k+'\n' for k in sorted(files)).encode()
    return files


def generate(z,files):
    with zipfile.ZipFile(z,mode='w') as archive:
        for name,raw in sorted(files.items()):
            item=zipfile.ZipInfo(PREFIX+name,(2026,12,30,0,0,0))
            item.create_system=3
            item.external_attr=0o100644<<16
            method=zipfile.ZIP_STORED if name.endswith('.d15u8') else zipfile.ZIP_DEFLATED
            archive.writestr(item,raw,compress_type=method,compresslevel=9)


def main(source,target):
    files=inputs(source)
    with target.open('xb') as f:generate(f,files)
    with zipfile.ZipFile(target) as z:
        U.need(z.namelist()==[PREFIX+k for k in sorted(files)] and z.testzip() is None,'inventory')
        for k,b in files.items():
            U.need(z.read(PREFIX+k)==b,'different contents',k)
    with target.open('rb') as f:
        digest=hashlib.file_digest(f,'sha256').hexdigest()
    print('PASS U8 package',len(files),'files',target.stat().st_size,'bytes',digest)


if __name__=='__main__':
    if len(sys.argv)!=3:raise SystemExit('Use python3 -IBS bits/pack_u8.py INPUT-DIR NEW-ZIP')
    main(*map(Path,sys.argv[1:]))

