"""Verify or export the affine tables in the sensitivity supplement.
No search routine or solver is used. Each export passes both word checkers.
"""
from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from fractions import Fraction as Q
import argparse,runpy,sys
if not __debug__:raise SystemExit('enable assertions')
U=Path(__file__).resolve().parents[1]
ins=runpy.run_path(str(U/'common'/'tables.py'))
catalog=ins['catalog']
sec=ins['sec']
extras={
  'middle188':catalog['middle188'],
  'q2example':('rankfront/q2-replacement',None,187,14,22,'3/130'),
  'x0188':('shorter-q/eightC-9-2',None,188,14,22,'1/44'),
  'x1188':('shorter-q/eightC-5',None,188,14,22,'3/130'),
  'alt188':('shorter-q/eightB-5',None,188,14,22,'3/130'),
  'end188':('shorter-q/eight-5',None,188,14,22,'3/130'),
  'move187':('read-one/move',None,187,14,21,'99/3202'),
  'skip187':('read-one/skip',None,187,14,21,'1/27'),
  'start189':('read-joint89/left189',None,189,14,22,'3/134'),
  'asym189':('read-joint89/asym189',None,189,14,22,'1/44'),
  'alt189':('shorter-q/alt-9-2-S',None,189,14,22,'1/44'),
  'half189':('read-joint89/half189',None,189,14,22,'1/44'),
  'curve23':('joint21/curve3',None,187,14,21,'9/358'),
  'curve92':('joint21/curve5',None,187,14,21,'21/682'),
  'joint21':('joint21/joint21',None,187,14,21,'3/122'),
  'joint188':('joint188/joint188',None,188,14,22,'1/44'),
  'joint189':('joint189/joint189',None,189,14,22,'3/134'),
  'edge187':('shorter-q/edge-15-2',None,187,14,22,'1/40'),
  'joint187':('joint187/joint187',None,187,14,22,'3/130'),
  'square187':('collapse187/square187',None,187,14,22,'3/130'),
  'fixed19':('slicelower/fixed19',None,187,19,21,'1/50'),
  'one18':('slicelower/one18',None,187,18,21,'1/46'),
  'two17':('slicelower/two17',None,187,17,21,'1/46'),
  'three16':('slicelower/three16',None,187,16,21,'3/130'),
  'five15':('slicelower/five15',None,187,15,21,'3/118'),
  'seven14':('slicelower/seven14',None,187,14,21,'3/122'),
}
catalog.update(extras)
def audit(name):
    ins['inspect'](name)
    doc,axes=ins['read'](name)
    assert sec['lift'](doc,axes,sec['bary'],sec['bary'])==doc
    width=catalog[name][2]
    # Frozen prefix laws through layer 0. The stopping decoder at layer
    # 1 is allowed to change. These certificates share that of
    # static187, which differs from the original in exactly 48 states.
    old=ins['original']['layers'][1]
    base=ins['read']('static187')[0]['layers'][1]
    assert sum((a['skip'],a['read'])!=(b['skip'],b['read'])
               for a,b in zip(old,base,strict=True))==48
    assert all((a['skip'],a['read'])==(b['skip'],b['read'])
               for a,b in zip(base,doc['layers'][1],strict=True))
    cases=[(sec['unit'](i),sec['unit'](j))for i,j in sec['grid']]
    parse=sec['vector']
    more=[(sec['bary'],sec['bary']),
          (parse('0,1/3,0,2/3'),parse('3/7,0,4/7,0')),
          (parse('1/2,1/3,1/9,1/18'),parse('1/13,6/13,5/13,1/13'))]
    out=[]
    signatures=set()
    for p,q in cases+more:
        d=sec['lift'](doc,axes,p,q)
        assert d['layers'][:2]==doc['layers'][:2]
        raw=sec['normalize'](d)
        sec['verify'](raw,p,q,width)
        signatures.add(sha256(raw).digest())
        out.append(d)
    assert len(signatures)==len(out)==19
    sec['common'](out[:16],range(width))
    print('PASS affine audit',name,width,'16 corners and 3 interior or boundary profiles')
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    args=parser.add_mutually_exclusive_group()
    args.add_argument('--check',choices=list(extras)+['all'])
    args.add_argument('--emit',nargs=3,metavar=('TABLE','P','Q'))
    a=parser.parse_args()
    if a.emit:
        name,p,q=a.emit
        if name not in extras:parser.error('choose from '+', '.join(extras))
        try:p,q=map(sec['vector'],(p,q))
        except argparse.ArgumentTypeError as e:parser.error(str(e))
        with redirect_stdout(sys.stderr):raw=ins['emit'](name,p,q)
        sys.stdout.buffer.write(raw)
    elif a.check:
        for name in (extras if a.check=='all' else [a.check]):audit(name)
    else:
        for name in extras:ins['inspect'](name)
if __name__=='__main__':main()
