"""Recheck the compulsory event and the sharp trade-off, including every quote."""
from pathlib import Path
import runpy

HERE=Path(__file__).resolve().parent
BASE=runpy.run_path(str(HERE.parent/'stability/replay.py'))
DRIVER=BASE['DRIVER']
MODULES='Cylinder LastSkip CylinderCost CylinderBounds InvoiceSwap InvoiceStep ForcedHead Marker MarkedFlow OneWord Isolated Quote00005 Quote00014 Quote00023 Quote00113 Quote00122 Quote01112 Quote11111 QuoteHead Cylinder15'.split()
REVIEW='CylinderReview'
PASS='PASS 90 modules, 2 foundation and 69 cylinder reports'


def sources():
    data,_=BASE['sources']()
    del data['StabilityReview.lean']
    result=DRIVER['sources'](HERE,data,MODULES,REVIEW,69)
    check=DRIVER['check']
    check(len(result[0])==90,'dependency count')
    primal=runpy.run_path(str(HERE/'primal.py'))
    proposal=runpy.run_path(str(HERE/'propose.py'))
    values=primal['load']()
    primal['verify'](values,False)
    total=0
    for f,row in values.items():
        name='Quote'+proposal['tag'](f)+'.lean'
        body,n=proposal['row'](f,row)
        check(result[0][name]==body.encode(),name)
        total+=n
    head,n=proposal['head'](values)
    check(result[0]['QuoteHead.lean']==head.encode() and (total,n)==(3497,19),'forced start')
    return result


def validate(text):
    DRIVER['validate'](text,*sources(),PASS)


if __name__=='__main__':
    DRIVER['run'](*sources(),PASS)
