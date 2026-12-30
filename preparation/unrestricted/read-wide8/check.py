"""Exact verifier for Q(sqrt(65521)). No solver imports. Uses the full ordered-word
and observed-TV checker read-joint89/verify.py with a change of coefficient field."""
from pathlib import Path
import runpy, os, sys, json
from hashlib import sha256
from fractions import Fraction as F
assert __debug__
wd=Path(__file__).resolve().parent
qd=runpy.run_path(str(wd/'quadratic.py'))
Alg,H=qd['Q'],qd['H']
def number(x=0,b=1):
    if isinstance(x,Alg):return x/b
    if isinstance(x,str)and '~' in x:return Alg(x)/b
    return F(x)/b
def verifier():
    loc=wd.parent/'read-joint89'/'verify.py'
    src=loc.read_text()
    print('Original checker SHA256',sha256(src.encode()).hexdigest(),flush=True)
    env={'__file__':str(loc),'__name__':'checkpoint'}
    head=src.index('    D=lcm(')
    tail=src.index('    def decode(',head)
    src=src[:head]+'    D=1\n    number=Q\n'+src[tail:]
    exec(compile(src,'verify-quadratic','exec'),env)
    env['Q']=number
    return env['verify']
def get():
    arr=[]
    for f,h in [('cap.json','2bc61468b0a27513e1ebb7098582f93735c51b28e4671a4dbe806e569e7bade5'),('cap-axes.json','e388572df6f870c6d54100ca3b4e248388e73aa62f902027f6e5dd2eb6b7d3ba')]:
        raw=(wd/f).read_bytes()
        assert sha256(raw).hexdigest()==h
        def unique(rows):
            assert len(dict(rows))==len(rows)
            return dict(rows)
        arr.append(json.loads(raw,object_pairs_hook=unique))
    return arr
if __name__=='__main__':
    check=verifier()
    check(*get(),2/H,3/(150-4*H))
