"""Verify the K10 reading copy. Optionally add its eight omitted files from the exact E/F ZIP."""
import argparse,hashlib,subprocess as sp,sys
from pathlib import Path
if not __debug__ or sys.version_info<(3,11):
    raise SystemExit('Use CPython 3.11+ with assertions')
HERE=Path(__file__).resolve().parent
KIT=HERE/'2026-12-30-K10'
SUMS='c821bd17d4f74f30fb64d65480c1b4e98d2cc712d12bb1d6e0f7e8731fc3e7bc'
EF='85f66e3e25d60d1b2b7026c3778345ad1e42c5daebd85fdaef629ce6b827ff9b'
ZIP='007b43ddccc0cd2463b7a09218372017542717c26e63770b6af28bac5bd004b3'


def require(valid,message):
    if not valid:raise ValueError(message)


def sha(path):
    require(path==path.resolve() and path.is_file(),path.name)
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()


def check():
    sm=KIT/'SHA256SUMS'
    require(sha(sm)==SUMS,'wrong edition')
    present=(KIT/'ku').exists()
    require(not (KIT/'ku').is_symlink(),'unexpected packet symlink')
    files=data=0
    for line in sm.read_text().splitlines():
        h,k=line.split('  ')
        if k.startswith('ku/'):
            data+=1
            if not present:continue
        require(sha(KIT/k)==h,k)
        files+=1
    require(data==8 and files==56+int(present)*8,'unexpected inventory')
    print('PASS',files+1,'files including the full edition manifest',flush=True)
    return present


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--add-from-ef',type=Path,metavar='E/F-ZIP',help='create a new ku directory next to the paper')
    args=p.parse_args()
    present=check()
    if args.add_from_ef is not None:
        require(not present,'ku already present. Run without --add-from-ef to verify it.')
        path=args.add_from_ef.resolve(strict=True)
        require(sha(path)==EF,'expected the original E/F ZIP')
        sp.run([sys.executable,'-IBS','k10.py','--pack',str(path),'--save','ku'],check=True,cwd=KIT)
        require(check(),'missing data')
        present=True
    if not present:
        print('Reading copy verified. Eight data files omitted. No data replay or Lean run.')
        return
    sp.run([sys.executable,'-IBS','verify.py'],check=True,cwd=KIT)
    sys.path.insert(0,str(KIT))
    import reproduce
    contents=reproduce.files()
    raw=reproduce.build(contents)
    require(hashlib.sha256(raw).hexdigest()==ZIP,
            'All individual files match but the outer ZIP differs. Check the DEFLATE implementation.')
    print('PASS rebuilt the complete offline ZIP in memory, SHA256',ZIP)


if __name__=='__main__':main()

