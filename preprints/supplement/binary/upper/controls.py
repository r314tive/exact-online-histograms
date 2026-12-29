"""Mutation tests for the two exact replays, in memory only."""
import runpy,sys
from pathlib import Path
from unittest.mock import patch
import json
from fractions import Fraction as Q
mod=runpy.run_path(str(Path(__file__).with_name('check.py')))
kind=sys.argv[1]if len(sys.argv)>1 else 'opt'
for tag,start in [('20','AA'),('11','AB')]:
    p=Path(__file__).with_name(kind+'-'+tag+'.json')
    for fault in ('weight','duplicate','wrong-start','missing'):
        doc=json.loads(p.read_text())
        if fault=='weight':doc['entries'][0][-1]=str(Q(doc['entries'][0][-1])+Q(1,10**24))
        if fault=='duplicate':doc['entries'].append(doc['entries'][0])
        if fault=='wrong-start':doc['c']=[0,2]
        if fault=='missing':doc['entries'].pop()
        with patch.object(Path,'read_text',return_value=json.dumps(doc)):
            for name,test in [('verify',lambda:mod['ver']['verify'](p.name,tuple(map(int,tag)),doc['d'])),('cross',lambda:mod['cross']['replay'](start,doc['d'],kind+'-%d%d.json'))]:
                try:test()
                except AssertionError:print('rejected',tag,fault,name)
                else:raise AssertionError((tag,fault,name))
