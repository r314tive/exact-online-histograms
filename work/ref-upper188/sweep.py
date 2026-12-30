"""One exact phase I pass for each chosen rational pair."""
from fractions import Fraction as Q
import runpy, os, sys, platform, hashlib,json,gzip
from pathlib import Path
assert __debug__ and os.nice(0)>=15
wd=Path(__file__).resolve().parent
u=wd.parent
file=wd/'refit.py'
src=file.read_text().split("if __name__=='__main__':")[0]
src=src.replace(" z['init'](189,t)"," z['init'](189,t,Q(0),theta)")
src=src.replace(" exec(src,env)"," src=src.replace(\"    face=runpy.run_path(str(u/'common/rows.py'))\", \"    face=CACHE\")\n env['CACHE']=CACHE\n exec(src,env)")
print(sys.version,platform.platform(),platform.machine(),os.nice(0))
CACHE=runpy.run_path(str(u/'common/rows.py'))
for arg in sys.argv[1:]:
 theta=Q(arg)
 env={'__file__':str(file),'CACHE':CACHE,'theta':theta}
 exec(src,env)
 try:r=env['refit'](Q(1),'sweep-'+arg.replace('/','_'))
 except ValueError as ex:print('invalid',ex);continue
 if r:print('FOUND',arg);break
