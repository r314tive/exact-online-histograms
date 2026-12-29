"""Verify all cases in the two folders. Paths supplied on the command line override the default."""
import gzip
import sys,json
from pathlib import Path
from itertools import combinations_with_replacement
from replay import demand, verify
if __name__=='__main__':
    here=Path(__file__).absolute().parent
    files=list(map(Path,sys.argv[1:])) or [p for d in (here,here.parent/'fixed') for p in d.glob('zero-11-*.json.gz')]
    need={tuple(reversed(p)) for p in combinations_with_replacement(range(6),5) if sum(p)==5}
    demand(len(files)==len(need),'expected seven certificates')
    print('counts\tD\tsuffixes\ttranscripts\tentries_nonzero\texcess')
    for f in sorted(files,key=lambda p:p.name):
        c,d,val=verify(json.loads(gzip.decompress(f.read_bytes())))
        demand(d==6 and val==0,'wrong target')
        need.remove(c)
    demand(not need,'missing start')
