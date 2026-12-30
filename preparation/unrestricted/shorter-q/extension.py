"""Interoperability and exact arithmetic for the quadratic extension."""
from pathlib import Path
from fractions import Fraction as Q
import runpy, os, sys, json, hashlib, subprocess, copy
if not __debug__:raise SystemExit('use python3 -IBS')
here=Path(__file__).resolve().parent
c=runpy.run_path(str(here/'choose.py'))
alg=c['rad']
root=alg['H']
real=alg['num']
check=alg['verify']
sec=c['sec']
vertex=sec['unit'](3)
a=(Q(1,9),Q(4,9),Q(1,3),Q(1,9))
b=(Q(1,29),Q(2,29),Q(10,29),Q(16,29))
enc=sec['normalize']
def word(vec):return ','.join(map(str,vec))
def verify_cases():
    # The integer-pair checker also accepts the rational branches.
    wanted=0
    for case in c['cases']():
        n,B,price21,exact=case
        seg,(Lp,Lq,L),read=c['select'](*case)
        doc=read(a,b)
        assert check(enc(doc),a,b,n)
        if seg=='radical':
            c['exercise'](*case,full=True)
            print('PASS radical endpoint and interior',B,flush=True)
            wanted+=1
    assert wanted==3
    for d,alpha in [(root,'Bstar'),(Q(47,5),str(Q(3)/(150-4*Q(47,5))))]:
        raw=enc(alg['builder'](d)(a,b))
        got=subprocess.run([sys.executable,'-IBS',str(here/'choose.py'),'--emit','188',
                             alpha,word(a),word(b),'--exact'],capture_output=True,check=True)
        assert got.stdout==raw and b'PASS width 188' in got.stderr and b'PASS select' in got.stderr
        print('PASS emitted',alpha,hashlib.sha256(raw).hexdigest())
    print('PASS integer pairs for 40 selector cases including all radical reports')
if __name__=='__main__':verify_cases()
