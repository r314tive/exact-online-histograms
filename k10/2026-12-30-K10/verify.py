"""Verify the private apparatus. Does not launch Lean or write any files.
--replay repeats all counts and the complete E/F recovery in memory.
"""
from pathlib import Path
import argparse,hashlib,subprocess as sp,sys,re
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D))
import reproduce,check_lean,k10 as K
if not __debug__:raise SystemExit('Use CPython 3.11+ with assertions')
PINS={
    'proof.log':'3347255b414178cd5c6ac42fbcd0da5e6ea0f2f7d2ccafc1b1e1dc105f0fb259',
    'referee.tsv':'724c09fac741087b81b3c25db53cb5b211f81bdbd7b5d3122d49d29fe836b6b8',
    'three-families.log':'9f3570e039f72da44659eda3d1a79bdd117a8387a3ae52f74c927a512a5cdf2b',
    'references.html':'5c7866b9f00f4ac7e193ae64cd7810c32dec81716e3fc0e789b0722e77eb67f6',
    'distance-words.pdf':'9159c9e5c6f7be74b0d0c595c37002c48ad652a14f5394286776ade685b7ad2b',
    'checks.log':'132240cfeca4fcf5bdcdffb88a244942f839ff5a512671cc9553ff83be67a45e',
    'census.log':'6cff995bd5c9921599b703d3d5a1759fe968f95125a38bea5ea201fb838c33eb',
    'minimum.log':'788198e2c2ca9dda9ac3438639c5de2e2e55116cdbdfeebe04cea258fbdde1cf',
    'factorials.log':'5946f2e2f2298480031543310b4eeb9de2cf3ebe7360e93ef67346d8e4cb6c44',
    'recover.log':'fe0626d35ab98022b54ce25438391fbe4f86e6e1bce323e3a119a933cccba4fa',
    'compare.log':'286be99a96f69e89d6baba311dfd85f46926803eeb3d2d6868e1081c7ef1f8df',
    'j9.log':'d4eedbcda37b7da77623073c206a7cf31c8edd84c0f9fd9f80845129de7a80ba',
    'v3.log':'8c9c5adf3aa02f10f33dce00ffe2a17abf6f36b92731e4f455113c20e69ce9d4',
    'pack.log':'15590035db65cf8f5f53375c562ec76e5507a4fc239ca303f23900b165c43982'
}


def output(*argv):
    print('RUN',*argv,flush=True)
    return sp.check_output([sys.executable,'-IBS',*argv],cwd=D).decode().splitlines()


def records():
    files=reproduce.files()
    for k,h in PINS.items():
        assert K.digest(files[k])==h,k
    expected=check_lean.inventory('References')
    check_lean.receipt('References',files['proof.log'].decode().splitlines()[1:],expected)
    for k in K.ORDER:K.stored(D/'ku','U',k)
    K.read_checked(D/'ku/other.bin',1263329,K.U.REST)
    ledger=files['three-families.log'].decode().splitlines()
    assert len(ledger)==24
    for t in K.INFO:
        for k,r in K.INFO[t].items():
            (a,h),(b,z)=r['before'],r['after']
            assert ledger.count(f"CASE {t} {k} {a} {b} {r['changed']} {h} {z}")==1
        b=K.TOTAL[t]
        assert ledger.count(f'TOTAL {t} {b+2474450} {b} 2474450 22')==1
    links=0
    for page in [f for f in files if f.endswith(('.md','.html'))]:
        pattern=r'href="([^"]+)"' if page.endswith('.html') else r'\]\(([^)]+)\)'
        for v in re.findall(pattern,files[page].decode()):
            if not v.startswith('https://'):
                assert v.split('#')[0] in files,(page,v)
                links+=1
    print('PASS 21 identities in the three-family ledger, seven K10U packets and the archive remainder')
    print('PASS 87 theorem records, two counted families and',links,'local links. No Lean process launched.')


def compare(k,actual):
    expected=(D/(k+'.log')).read_text().splitlines()
    if expected!=actual:raise ValueError(('output differs from',k+'.log'))
    print('MATCH',k,len(actual),'lines',flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay',action='store_true',help='recalculate and restore the entire E/F ZIP in memory')
    parser.add_argument('--original',type=Path,metavar='EF-ZIP',help='also compare, regenerate K10U and round-trip V3')
    parser.add_argument('--j9',type=Path,metavar='DIR',help='also round-trip J9, supplied separately')
    a=parser.parse_args()
    records()
    if a.replay or a.original:
        compare('checks',sum((output(k+'.py') for k in ('limit','edge','bad','spellings')),[]))
        for k in ('census','factorials','minimum'):compare(k,output(k+'.py'))
        if a.original:
            path=a.original.resolve(strict=True)
            compare('compare',output('k10.py','--check','--zip',path))
            compare('pack',output('k10.py','--pack',path,'--data','ku'))
            compare('v3',output('k10.py','--v3',path))
        else:
            compare('recover',output('k10.py','--check'))
    if a.j9:compare('j9',output('k10.py','--j9',a.j9.resolve(strict=True)))
    print('PASS all requested checks')


if __name__=='__main__':main()
