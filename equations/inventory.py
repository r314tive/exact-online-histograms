"""Check every entry of a fresh source extraction with a platform-independent manifest."""
from hashlib import sha256
from pathlib import Path,PurePosixPath
import re
if not __debug__: raise SystemExit('enable assertions')
base=Path(__file__).resolve().parent

def main():
    seen={}
    for line in (base/'SHA256SUMS').read_text(encoding='ascii').splitlines():
        p=re.fullmatch(r'([0-9a-f]{64})  ([a-zA-Z0-9_./-]+)',line)
        assert p,line
        name=p[2]
        loc=PurePosixPath(name)
        assert not loc.is_absolute() and '..' not in loc.parts and str(loc)==name
        assert name!='SHA256SUMS' and name not in seen
        seen[name]=p[1]
    assert list(seen)==sorted(seen) and 'inventory.py' in seen
    allnames=set()
    for f in base.rglob('*'):
        assert not f.is_symlink(),f
        if not f.is_dir():
            assert f.is_file(),f
            allnames.add(f.relative_to(base).as_posix())
    assert allnames==set(seen)|{'SHA256SUMS'},allnames.symmetric_difference(set(seen)|{'SHA256SUMS'})
    for name,digest in seen.items():
        assert sha256((base/name).read_bytes()).hexdigest()==digest,name
    print('PASS inventory',len(seen),'payloads',sha256((base/'SHA256SUMS').read_bytes()).hexdigest())

if __name__=='__main__':main()
