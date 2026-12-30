"""Replay two cross-frame codes. T7 is fixed per row. U8 is conditional.
Neither encoder takes saved split depths as input.
"""
from pathlib import Path
from collections import Counter
import argparse,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import resolved,replay
from shared import need,digest


def run(path=None,data=None):
    if path is None and data is None:
        if (HERE/'data').is_dir():data=HERE/'data'
        else:path=replay.FULL
    for opt,target,erased in (('T7',72994732,13039916),('U8',72930506,13559837)):
        C=Counter()
        total=0
        with replay.archive(path) as ar:
            for k in replay.ORDER:
                if ar:raw=ar.read('codec/data/'+k+'.d15v3')
                else:raw=replay.C6.convert(replay.load_c6(data,k),k,False)[0]
                file,n=resolved.convert(raw,k,True,opt=='U8')
                original,m=resolved.convert(file,k,False,opt=='U8')
                need(n==m and original==raw,'roundtrip',k)
                C.update(n)
                print(replay.line(k,opt,n))
                print('RESTORED',k,len(file),digest(file),digest(original),flush=True)
                total+=len(file)
        need(total==target and C['rows']==305661 and C['old']==13929
             and C['input']==388667689 and C['saved']==erased,'unexpected totals')
        print(replay.line('TOTAL',opt,C))
        print('PASS',opt,total)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    source=p.add_mutually_exclusive_group()
    source.add_argument('--zip',type=Path)
    source.add_argument('--data',type=Path)
    opt=p.parse_args()
    run(opt.zip,opt.data)
