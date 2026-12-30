"""Recheck the rational conditional comparison and best tail constants."""
from pathlib import Path
import runpy

HERE=Path(__file__).resolve().parent
BASE=runpy.run_path(str(HERE.parent/'stability/replay.py'))
DRIVER=BASE['DRIVER']
MODULES='Centers Continuation LawPaths PathSymmetry PathOrder PathOpen Association Tilt Walk ChangeLaw Conditional GradeGain CoverPrice AllThresholds FinalConditional'.split()
REVIEW='ConditionalReview'
PASS='PASS 85 modules, 2 foundation and 98 conditional reports'


def sources():
    data,_=BASE['sources']()
    del data['StabilityReview.lean']
    result=DRIVER['sources'](HERE,data,MODULES,REVIEW,98)
    DRIVER['check'](len(result[0])==85,'dependency count')
    return result


def validate(text):
    DRIVER['validate'](text,*sources(),PASS)


if __name__=='__main__':
    DRIVER['run'](*sources(),PASS)
