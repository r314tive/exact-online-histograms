"""Rebuild the private appendix in a new directory with cached Tectonic resources."""
from pathlib import Path
import os,hashlib,sys,subprocess as sp,shutil,re
import reportlab
ROOT=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def typeset(out):
    out=out.resolve()
    out.mkdir()
    name='distance-words'
    for k in ('figures.py',name+'.tex'):shutil.copyfile(ROOT/k,out/k)
    env={k:os.environ[k] for k in ('HOME','PATH','TMPDIR','TMP','TEMP','SystemRoot') if k in os.environ}
    env.update(LANG='en_US.UTF-8',LC_ALL='en_US.UTF-8',SOURCE_DATE_EPOCH='1798588800')
    print(sp.check_output(['tectonic','--version'],text=True,env=env).strip(),'ReportLab',reportlab.Version)
    sp.run([sys.executable,'-IB','figures.py'],cwd=out,env=env,check=True)
    with (out/'terminal.log').open('xb') as f:
        sp.run(['tectonic','-C','--keep-logs',name+'.tex'],cwd=out,env=env,
               stdout=f,stderr=sp.STDOUT,check=True)
    for k in ('two-spellings','choice-bits',name):
        p=out/(k+'.pdf')
        print('PDF',p.name,p.stat().st_size,sha(p))
    warnings=[]
    for f in (out/'terminal.log',out/(name+'.log')):
        warnings.extend(line for line in f.read_text().splitlines() if
            re.search('warning:|undefined|overfull|error:|missing character',line,re.I))
    if warnings:raise ValueError(warnings[:6])
    ref=ROOT/(name+'.pdf')
    if ref.is_file():
        if ref.read_bytes()!=p.read_bytes():raise ValueError('PDF bytes differ. Check compiler, fonts and libraries.')
        print('PASS byte-identical appendix')
if __name__=='__main__':
    if len(sys.argv)!=2 or not __debug__:raise SystemExit('Use python3 -IB typeset.py NEW-DIR')
    typeset(Path(sys.argv[1]))
