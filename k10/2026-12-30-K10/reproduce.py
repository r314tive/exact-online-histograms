"""Verify the extracted file inventory, optionally rebuild the outer archive."""
import argparse,hashlib,io,re,sys,zipfile
from pathlib import Path
if not __debug__ or sys.version_info<(3,11):raise SystemExit('Use CPython 3.11+ with assertions')
D=Path(__file__).resolve().parent
PREFIX='2026-12-30-K10/'


def sha(b):
    return hashlib.sha256(b).hexdigest()


def files():
    content={}
    content['SHA256SUMS']=(D/'SHA256SUMS').read_bytes()
    for line in content['SHA256SUMS'].decode('ascii').splitlines():
        h,k=line.split('  ')
        assert k not in content and re.fullmatch(r'(ku/)?[a-zA-Z0-9][a-zA-Z0-9_.-]*',k)
        f=D/k
        assert f.is_file() and f==f.resolve(),k
        content[k]=f.read_bytes()
        assert sha(content[k])==h,k
    assert len([k for k in content if k.startswith('ku/')])==8
    print('PASS inventory',len(content)-1,'entries, SHA256SUMS',sha(content['SHA256SUMS']))
    return content


def build(content):
    target=io.BytesIO()
    with zipfile.ZipFile(target,'w') as archive:
        for path,data in sorted(content.items()):
            item=zipfile.ZipInfo(PREFIX+path,(2026,12,30,0,0,0))
            item.create_system=3
            item.external_attr=0o100644<<16
            method=zipfile.ZIP_STORED if path.endswith('.d15k10u') else zipfile.ZIP_DEFLATED
            archive.writestr(item,data,compress_type=method,compresslevel=9)
    with zipfile.ZipFile(target) as z:
        assert z.namelist()==[PREFIX+k for k in sorted(content)] and z.testzip() is None
        for k,b in content.items():assert z.read(PREFIX+k)==b,k
    raw=target.getvalue()
    print('PASS ZIP',len(content),'files',len(raw),'bytes SHA256',sha(raw))
    return raw


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--compare',type=Path,metavar='EXISTING-ZIP')
    mode.add_argument('--save',type=Path,metavar='NEW-ZIP')
    a=parser.parse_args()
    content=files()
    if a.compare is not None:
        assert a.compare.read_bytes()==build(content)
        print('IDENTICAL complete K10 archive')
    if a.save is not None:
        b=build(content)
        with a.save.open('xb') as f:f.write(b)
        assert a.save.read_bytes()==b
        print('WROTE',a.save)


if __name__=='__main__':main()
