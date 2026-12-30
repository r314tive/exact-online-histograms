"""Verify the finite calculations for the single-prefix results, offline.

This script executes local Python code and three checks using the pinned
EF decoder. Use a trusted copy. No LP solver, network or Lean required.
"""
from pathlib import Path
from fractions import Fraction as Q
import hashlib,sys,subprocess
HERE=Path(__file__).resolve().parent
BASE=HERE.parent
FILES={
    'four-step.json':'8ee8db7458407ff2f7c181f5fbccf23ba81361dd1c8be20ad28603d752d99cf0',
    'schedule.json':'d4daa8cea7ebbce8655339f60ebfaa495ce955373412bf4b5de20c76e474452c',
    'simpleplan4.json':'81bbea6d48fe95f81972bf898b205c4748dd7a11715bd6bbfee08c7b7d27c371',
    'three-step.json':'f0c7eae61527e43997a7e005de4782ed86629d001091feaf28761f3bf1e25a1d'
}
CHECKS=[
 ('small','P(all five) 2/5 upper 9/20 excess 11/20 uniform mean 11/4860'),
 ('upper','one alternative 2700 18018 150/1001'),
 ('three','PASS local attainment after 12 known inputs, 258 transcripts and 155 stops'),
 ('fourcheck','PASS 14 dual tables, 9412 prices, 195500 nonnegative columns'),
 ('robust','price edits 72245 maximum slopes 2 1'),
 ('exchange','PASS 70 labelled histograms, 350 last inputs, 128 masks, 116 labelled neighbours'),
 ('transport','PASS exact 0.057275 < F12 < 0.057276'),
 ('continuation','PASS three whole rows and a common subrow, exact price radius 13/200')]
def verify(s):
    if not __debug__:raise SystemExit('Run with assertions enabled.')
    for file,h in FILES.items():assert hashlib.sha256((HERE/file).read_bytes()).hexdigest()==h
    assert [l[4:] for l in s.splitlines() if l.startswith('RUN ')]==[k for k,_ in CHECKS]
    assert all(phrase in s for _,phrase in CHECKS)
    assert 'PASS matching four-step policy 7885 positive weights, 1554 780' in s
    assert 'PASS sharp maximum with eleven known letters 7237/50050' in s
    assert 'PASS 12 common continuation 1737 full prefixes, 642 answer cells, 259 histories' in s
    assert 'PASS shared supplies 88 masks' in s
    assert s.count('REJECT ')==10
    rows=s.splitlines()
    def get(label):
        line,=[r for r in rows if r.startswith(label+' ')]
        return Q(line.split()[1])
    radius,=[Q(r.split()[-1]) for r in rows if r.startswith('price radius ')]
    assert radius==get('F12') and get('L')<get('F14')<get('F13')<radius<Q(13,200)
    assert s.endswith('PASS all eight arithmetic checks\n')
    print('PASS 4 pinned tables, 8 arithmetic checks, 10 adverse controls')

def main():
    if len(sys.argv)!=1 or sys.version_info<(3,11) or not __debug__:
        raise SystemExit('Use python3 -IBS frontier/replay.py with CPython 3.11+')
    parts=[]
    for name,phrase in CHECKS:
        line='RUN '+name+'\n'
        print(line,end='',flush=True)
        p=subprocess.run([sys.executable,'-IBS',name+'.py'],cwd=HERE,stdout=subprocess.PIPE,check=True)
        text=p.stdout.decode('utf-8')
        assert phrase in text
        print(text,end='',flush=True)
        parts.append(line+text)
    s=''.join(parts)+'PASS all eight arithmetic checks\n'
    print('PASS all eight arithmetic checks')
    verify(s)
    saved=BASE/'evidence/frontier.log'
    if saved.is_file():
        assert saved.read_bytes()==(s+'PASS 4 pinned tables, 8 arithmetic checks, 10 adverse controls\n').encode()
        print('PASS exact comparison with the saved standard output')
if __name__=='__main__':main()
