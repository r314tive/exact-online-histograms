from fractions import Fraction as Q
import sys
from operator import and_
from functools import reduce
from pathlib import Path
from collections import Counter
sys.path.insert(0,str(Path(__file__).parent.resolve()))
import finite as f
from finite import R,S,H,O
def joint(dst):
    return f.pieces(dst,S) + f.pieces(dst,R)
