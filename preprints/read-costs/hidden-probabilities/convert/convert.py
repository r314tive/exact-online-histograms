"""Generate D15 sparse checker inputs for one start."""
from pathlib import Path
import sys, gc, argparse
sys.path.insert(0,str(Path(__file__).resolve().parent))
import sparse, permute

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('case',choices=sparse.CASES)
parser.add_argument('--out',type=Path,default=sparse.ROOT)
args=parser.parse_args()
args.out.mkdir(parents=True,exist_ok=True)
sparse.ROOT=permute.ROOT=args.out
gc.disable()
sparse.emit(args.case)
gc.collect()
permute.export(args.case)
