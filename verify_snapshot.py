"""Verify every listed payload of a clean draft snapshot using only the standard library."""
from hashlib import sha256
from pathlib import Path, PurePosixPath
import re,sys

def verify():
    home=Path(__file__).resolve().parent
    listing=home/'SHA256SUMS'
    if listing.is_symlink():raise ValueError('unexpected manifest link')
    seen=set()
    size=0
    for line in listing.read_text(encoding='ascii').splitlines():
        h,k=line.split('  ',1)
        p=PurePosixPath(k)
        if not re.fullmatch('[a-f0-9]{64}',h) or not re.fullmatch('[-a-zA-Z0-9_./]+',k) or p.is_absolute() or '..' in p.parts or '.git' in p.parts or str(p)!=k or k in seen or k=='SHA256SUMS':
            raise ValueError('invalid entry '+k)
        f=home/p
        if not f.is_file() or f!=f.resolve() or sha256(f.read_bytes()).hexdigest()!=h:
            raise ValueError('missing or changed file '+k)
        seen.add(k)
        size+=f.stat().st_size
    actual={f.relative_to(home).as_posix() for top in home.iterdir() if top.name not in ('.git','SHA256SUMS')
            for f in ([top] if top.is_file() else top.rglob('*')) if f.is_file() and f.name!='.DS_Store'}
    if actual!=seen:raise ValueError('unexpected inventory '+repr(sorted(actual^seen)[:10]))
    print('PASS',len(seen),'payloads,',size,'bytes')
    print('SHA256SUMS',sha256(listing.read_bytes()).hexdigest())
    print('File integrity only. No proof or experiment was rerun.')

if __name__=='__main__':verify()
