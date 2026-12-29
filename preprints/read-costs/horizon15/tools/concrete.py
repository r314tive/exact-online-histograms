"""Check the direct expansion on all concrete contexts, without any Lean objects."""
from collections import Counter
from math import comb, factorial, prod
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys
import time

root=Path(__file__).resolve().parents[1]
if __name__=='__main__':
    os.chdir(root)
    sp.run([sys.executable,'-IBS','check-files.py','--concrete'],check=True)
sys.path.insert(0,str(root))
from counts import counts
cases='50000 22100 21110 11111 31100 32000 41000'.split()
name=Path('concrete-build/verify')

def compile_check():
    name.parent.mkdir()
    cmd=[os.environ.get('CXX','c++'),'-O3','-Wall','-Wextra','-std=c++17',
         'tools/verify.cpp','-lz','-o',str(name)]
    sp.run(cmd,check=True)

def sizes():
    states=comb(9,5)
    tab=json.loads((root/'reference/counts.json').read_text())
    for c in cases:
        row=counts(c)
        assert row==tab[c]
        mult=120//prod(factorial(n) for n in Counter(c).values())
        states+=mult*(row['P']+row['X'])
    assert states==42628815 and (states-1).bit_length()==26
    print('Expanded construction',states,'indices, 26 bits',flush=True)

def check(c,out):
    log=sp.run([str(name),str(out/(c+'.txt.gz'))],check=True,text=True,stdout=sp.PIPE).stdout
    print(log,end='',flush=True)
    m=re.findall(r'^PASS .* at depth 10 P=(\d+) X=(\d+) reps=(\d+) edges=(\d+) peakRSS=\d+$',log,re.M)
    row=counts(c)
    assert len(m)==1 and list(map(int,m[0]))==[row[k] for k in ('P','X','representatives','concreteEdges')]

def main(smoke):
    compile_check()
    sizes()
    for c in (cases[:1] if smoke else cases):
        out=name.parent/c
        out.mkdir()
        print(time.strftime('%FT%T%z'),'concrete',c,flush=True)
        sp.run([sys.executable,'-IBS','convert/convert.py',c,'--out',out],check=True)
        check(c,out)
        for tag in ('txt','frame','perm'):(out/f'{c}.{tag}.gz').unlink()
        out.rmdir()
    print('PASS concrete smoke' if smoke else 'PASS all seven concrete expansions')

if __name__=='__main__':
    if sys.argv[1:] not in ([],['--smoke']):raise SystemExit('usage: concrete.py [--smoke]')
    main(bool(sys.argv[1:]))
