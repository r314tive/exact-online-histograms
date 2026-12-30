"""Use the project's full stop/deficit verifier with the exact quadratic field."""
from pathlib import Path
import runpy, os, sys
assert __debug__
root=Path(__file__).resolve().parent
env=runpy.run_path(str(root/'quadratic.py'))
Q,Dstar=(env[k]for k in ('Q','Dstar'))
def fieldrun(path):
 src=path.read_text()
 assert src.count('from fractions import Fraction as Q')==1
 src=src.replace('from fractions import Fraction as Q','')
 e={'__file__':str(path),'__name__':'algebraic','Q':Q}
 exec(compile(src,str(path),'exec'),e)
 return e
check=fieldrun(root.parent/'read-joint89'/'verify.py')
def replay(which):
 d=Dstar if which=='hi'else Q(28,3)
 doc,raw=[check['read'](root/('alg-'+which+tail+'.json'))for tail in ('','-axes')]
 print('checking',which,d,'Lp',2/d,'Lq',3/(150-4*d),flush=True)
 check['verify'](doc,raw,2/d,3/(150-4*d))
if __name__=='__main__':
 for which in sys.argv[1:] or ['hi','lo']:replay(which)
