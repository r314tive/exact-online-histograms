"""Continuum certificate from nine raw tables. No search support or LP needed.
The only changed normalization is d_t=d-1/5 and the corresponding q label.
The formula for d_t is not a new lower bound on arbitrary machines.
"""
from pathlib import Path
import sys,os,runpy
from fractions import Fraction as Q
wd=Path(__file__).resolve().parent
assert __debug__
def load_code():
    path=wd.parent/'next-root8'/'verify_all.py'
    s=path.read_text()
    i,j=s.index('ranges='),s.index('args=argparse.ArgumentParser()')
    s=s[:i]+"ranges={'free':(Q(2029,200),Q(132,13))}\n"+s[j:]
    def sub(a,b):
        nonlocal s
        assert s.count(a)==1,(a,s.count(a))
        s=s.replace(a,b)
    sub("default='arc'","default='free'")
    sub("if i in (175,180,185):return d(s)","if i==175:return d(s)-Q(1,5)\n    if i==172:return Q(75,2)-d(s)+Q(1,5)\n    if i in (180,185):return d(s)")
    sub('if i in (167,172,177,182):','if i in (167,177,182):')
    sub('for test in (lambda t: (t-4)*qD(t),','for test in (lambda t:(t-4)*mass(175,t),lambda t: (t-4)*qD(t),')
    return s
if __name__=='__main__':
    source=load_code()
    ctx={'__file__':str(wd/'check.py'),'__name__':'__main__'}
    exec(compile(source,'next-root8/verify_all.py-adjusted-d2','exec'),ctx)
