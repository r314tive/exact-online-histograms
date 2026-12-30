"""Rebuild both working papers from the sealed sources in a new directory.
The compiler uses cached resources only. Existing files are never overwritten.
"""
from pathlib import Path
import hashlib,os,re,shutil,subprocess as sp,sys
ROOT=Path(__file__).resolve().parent
PAPERS=('occupancy-paths','single-cost')
FIGURES=('reading-order','tail-comparison','single-prefix','allocation')

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def compile_both(out):
    import reportlab
    version=sp.check_output(['tectonic','--version'],text=True).strip()
    print('Tectonic',version.split()[-1],'ReportLab',reportlab.Version,
          'SOURCE_DATE_EPOCH',1798588800,flush=True)
    env={k:os.environ[k] for k in ('HOME','PATH','TMPDIR','TMP','TEMP','SystemRoot') if k in os.environ}
    env.update(LANG='en_US.UTF-8',LC_ALL='en_US.UTF-8',SOURCE_DATE_EPOCH='1798588800')
    out=out.resolve()
    if out.is_relative_to(ROOT.parent):
        raise SystemExit('Choose a new directory outside the sealed handoff.')
    out.mkdir()
    target=out/'papers'
    target.mkdir()
    (out/'frontier').mkdir()
    shutil.copyfile(ROOT.parent/'frontier/schedule.json',out/'frontier/schedule.json')
    for f in ['figures.py','series.py']+[name+'.tex' for name in PAPERS]:
        shutil.copyfile(ROOT/f,target/f)
    sp.run([sys.executable,'-IB','figures.py'],cwd=target,check=True,env=env)
    for name in FIGURES:
        path=target/(name+'.pdf')
        print('FIGURE',name,path.stat().st_size,digest(path))
    for name in PAPERS:
        pdf=target/(name+'.pdf')
        log=target/(name+'.terminal.log')
        with log.open('xb') as f:
            sp.run(['tectonic','-C','--keep-logs',name+'.tex'],cwd=target,env=env,stdout=f,
                   stderr=sp.STDOUT,check=True)
        for f in (log,target/(name+'.log')):
            if re.search(r'warning:|undefined|overfull|error:|missing character',f.read_text(),re.I):
                raise ValueError('Inspect compiler diagnostics in '+f.name)
        print('PDF',name,pdf.stat().st_size,digest(pdf))
        if (ROOT/pdf.name).read_bytes()!=pdf.read_bytes():
            raise ValueError('PDF bytes differ for '+name+'. Check fonts, compiler and libraries.')
    print('PASS byte-identical working papers G and H')
if __name__=='__main__':
    if len(sys.argv)!=2 or not __debug__:raise SystemExit('Use python3 -IB papers/build.py NEW-DIR')
    compile_both(Path(sys.argv[1]))
