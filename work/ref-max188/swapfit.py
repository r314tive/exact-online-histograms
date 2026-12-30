from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('skewfit.py'))).items()if not k.startswith('__')})
def fixed(b,label,weight):
    init=b['initial']
    index=b['z']['index']
    def wrapped(mid,c):
        init(mid,c)
        c[label]={'skip':{str(index((0,0,0,1,4))):str(1-weight)},'read':[{str(index((0,0,0,1,j))):str(weight)}for j in range(5)]}
    b['initial']=wrapped
if __name__=='__main__':
    x=runpy.run_path(str(u/'ref-upper188/kfit2.py'))
    b=x['b']
    face=runpy.run_path(str(u/'common/rows.py'))
    configure(b,Q(1,4),(Q(2,11),)*3)
    fixed(b,8,Q(1,4))
    try:
        fit=x['solve'](face)
        if fit:save('swapfit',fit)
    except ValueError as exc:
        print(str(exc)[:500])
    print('cpu',time.process_time())
