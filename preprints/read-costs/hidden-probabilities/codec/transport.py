"""Portable, bounded D15V3 audit. Writes only the JSONL log on stdout by default."""
from pathlib import Path
import argparse,hashlib,json,sys,time,platform
sys.path.insert(0,str(Path(__file__).resolve().parent))
import d15v3 as q
try:import resource
except ImportError:resource=None
start=time.monotonic()
def log(report):
    if resource and sys.platform in ('darwin','linux'):
        report['peak_rss_bytes']=resource.getrusage(0).ru_maxrss*(1 if sys.platform=='darwin' else 1024)
    report['elapsed_s']=round(time.monotonic()-start,3)
    print(json.dumps(report,sort_keys=True,separators=(',',':')),flush=True)
def main():
    p=argparse.ArgumentParser()
    p.add_argument('source',type=Path,help='directory of .d15q or .d15v3 inputs')
    p.add_argument('reference',type=Path,help='D15Q2 metadata, codec/q2.json')
    p.add_argument('cases',nargs='*')
    p.add_argument('--out',type=Path,help='optional fresh output directory')
    p.add_argument('--restore',action='store_true',help='restore Q2, requiring literal Q2 byte identity')
    p.add_argument('--v3-reference',type=Path,help='optional expected D15V3 file metadata')
    args=p.parse_args()
    ref=json.loads(args.reference.read_text())
    vref=json.loads(args.v3_reference.read_text()) if args.v3_reference else {}
    ids=args.cases or list(q.CASES)
    q.require(len(ids)==len(set(ids)) and set(ids)<=set(q.CASES)==set(ref),'case list')
    if args.out:args.out.mkdir(exist_ok=False)
    log(dict(event='start',host=platform.platform(),python=sys.version,restore=args.restore,
             codec_sha256=q.hexsha(Path(q.__file__).read_bytes()),driver_sha256=q.hexsha(Path(__file__).read_bytes()),
             reference_sha256=q.hexsha(args.reference.read_bytes()),cases=ids))
    total=0
    current=0
    count=0
    for case in ids:
        source=args.source/(case+('.d15v3' if args.restore else '.d15q'))
        with source.open('rb') as f:
            src=[source.stat().st_size,hashlib.file_digest(f,'sha256').hexdigest()]
            f.seek(0)
            if args.restore:
                if vref:q.require(src==vref[case]['packed'],'V3 digest')
            else:q.require(src==ref[case]['packed'],'Q2 digest')
            if args.out:
                with (args.out/(case+('.d15q' if args.restore else '.d15v3'))).open('xb') as w:
                    result=q.transcode(f,w,restore=args.restore,emit=log)
            else:result=q.transcode(f,restore=args.restore,emit=log)
        q.require(result['case']==case and result['source']==src,'source mismatch')
        if args.restore:q.require(result['output']==ref[case]['packed'],'Q2 output digest')
        elif vref:q.require(result['output']==vref[case]['packed'],'V3 output digest')
        if vref:q.require(result['framed_raw_sha256']==vref[case]['framed_raw_sha256'],'frame digest')
        log(result)
        total+=result['source'][0]
        current+=result['output'][0]
        count+=result['frames']
    log(dict(event='complete',cases=ids,frames=count,source=total,output=current,saved=total-current))
if __name__=='__main__':main()
