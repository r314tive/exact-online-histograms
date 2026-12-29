"""Ranks for a machine with a free clock. Integer calculations, independent of Lean."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from joint import matrix,exact_rank

def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for D,target,cols,extra in ((14,358,252,232),(15,450,462,324)):
        r,c,h=exact_rank((t,v) for t,v in matrix(8,D-8) if t==8)
        assert (r,c,h)==(369,cols,extra)
        assert 126+h==target>max(330,126+(126 if D==14 else 252))
        print('D',D,'time 8, rows',r,'columns',c,'quotient',h,'joint',126+h)
    print('PASS two free-clock ranks')

if __name__=='__main__':check()
