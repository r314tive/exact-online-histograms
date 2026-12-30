"""Recheck the quantitative stability and extreme probabilities from source."""
from pathlib import Path
import runpy

HERE=Path(__file__).resolve().parent
DRIVER=runpy.run_path(str(HERE/'basis.py'))
MODULES='Mark Occupancy Ratio PairProduct Diversity Regret SharpControl Correction Cover CoverBound Positive Blocks Elementary Crown LowerTail'.split()
REVIEW='StabilityReview'
PASS='PASS 70 modules, 2 foundation and 133 stability reports'


def sources():
    data,_=DRIVER['basis']['sources']()
    del data['Reports.lean']
    result=DRIVER['sources'](HERE,data,MODULES,REVIEW,133)
    DRIVER['check'](len(result[0])==70,'dependency count')
    return result


def validate(text):
    DRIVER['validate'](text,*sources(),PASS)


if __name__=='__main__':
    DRIVER['run'](*sources(),PASS)
