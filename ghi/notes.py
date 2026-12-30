"""Checks for the small G/H/I review copy. No installation or network."""
from pathlib import Path
import contextlib,hashlib,io,re,runpy,sys,zipfile
HERE=Path(__file__).resolve().parent
EF='EF/upload/private-weights-lean.zip'
DIGEST='85f66e3e25d60d1b2b7026c3778345ad1e42c5daebd85fdaef629ce6b827ff9b'


def sha(path):
    with path.open('rb') as src:return hashlib.file_digest(src,'sha256').hexdigest()


def roster():
    small=(HERE/'REVIEW.sha256').is_file()
    manifest='REVIEW.sha256' if small else 'HANDOFF.sha256'
    planned=set()
    for line in (HERE/manifest).read_text(encoding='ascii').splitlines():
        h,k=line.split('  ',1)
        p=HERE/k
        assert p==p.resolve() and p.is_relative_to(HERE) and p.is_file() and k not in planned,k
        assert re.fullmatch('[a-f0-9]{64}',h) and sha(p)==h,k
        planned.add(k)
    paths=list(HERE.rglob('*'))
    assert not any(p.is_symlink() for p in paths)
    seen={p.relative_to(HERE).as_posix() for p in paths if p.is_file() and p.name!='.DS_Store'}
    extra={EF} if small and (HERE/EF).is_file() else set()
    assert seen==planned|{manifest}|extra,'inventory differs'
    if extra:assert sha(HERE/EF)==DIGEST,'wrong optional E/F archive'
    print('PASS',manifest,len(planned),'files')


def read(name):return (HERE/'evidence'/(name+'.log')).read_text(encoding='utf-8')
def program(name):return runpy.run_path(str(HERE/name))
def check(with_ef):
    if not __debug__ or sys.version_info<(3,11):raise SystemExit('Use CPython 3.11+ with assertions enabled.')
    roster()
    for name in ('series','examples'):
        output=io.StringIO()
        with contextlib.redirect_stdout(output):
            runpy.run_path(str(HERE/'papers'/(name+'.py')),run_name='__main__')
        assert output.getvalue()==read('papers-'+name)
    program('audit/savings.py')['verify']()
    last='PASS 4 pinned tables, 8 arithmetic checks, 10 adverse controls\n'
    saved=read('frontier')
    assert saved.endswith(last)
    program('frontier/replay.py')['verify'](saved[:-len(last)])
    print('PASS G calculations, H table and record checks')
    checker=program('bits/evidence.py')['validate']
    if with_ef:
        file=HERE/EF
        if not file.is_file():raise SystemExit('Place the published E/F archive at '+EF+' first.')
        assert sha(file)==DIGEST
        with zipfile.ZipFile(file) as z:
            assert len(z.infolist())==214 and z.testzip() is None
            checker(z)
        program('joint/closure.py')['check']()
        program('joint/audit.py')['run']()
        text=io.StringIO()
        with contextlib.redirect_stdout(text):program('joint/adverse.py')['run']()
        assert text.getvalue()==''.join(read('adverse-'+k).split('\n',1)[1]
                     for k in ('trial3','trial4','complete1'))
        assert text.getvalue().count('REJECT ')==50
        print('PASS joint coverage and 50 negative checks on the records')
    else:
        checker(None)
        print('External E/F data and joint proof coverage omitted. Use --with-ef for these checks.')
    print('PASS local evidence. No Lean process was run by this script.')


if __name__=='__main__':
    if sys.argv[1:] not in ([],['--with-ef']):raise SystemExit('Use python3 -IBS notes.py [--with-ef]')
    check(len(sys.argv)>1)
