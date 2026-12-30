"""Explore heterogeneous choices of row residual convention."""
from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('testfit.py'))).items()if not k.startswith('__')})
def split_swap(b,trip=(Q(1,4),Q(1,2),Q(1,4))):
    base=b['swap']
    src=base.__globals__
    def new(p,q):
        old=src['rho']
        out=None
        for t,labels in zip(trip,[(166,169,170,171,174,175,176,179,180,181,184,185),(167,168,172,173,177,178,182,183),(162,163,164,165)]):
            src['rho']=(0,0,Q(1,2),t,Q(1,2)-t)
            b0=base(p,q)
            if out is None:out=b0
            else:
                for l in labels:out['layers'][2][l]=b0['layers'][2][l]
        src['rho']=old
        return out
    return new
def test():
    env=runpy.run_path(str(u/'ref-upper188/kfit2.py'))
    b=env['b']
    face=runpy.run_path(str(u/'common/rows.py'))
    half=Q(1,2);quarter=Q(1,4)
    for static,special in [(quarter,quarter),(quarter,half),(half,half),(half,quarter)]:
        print('try',static,special,flush=True)
        theta=(Q(2,11),)*3
        configure(b,static,theta)
        current=split_swap(b,(quarter,half,special))
        orig=b['swap']
        b['swap']=current
        try:fit=env['solve'](face)
        except (ValueError,AssertionError)as e:
            print(type(e),str(e)[:200])
            fit=None
        b['swap']=orig
        if fit:
            save('splitfit',{'static':str(static),'special':str(special),'weights':fit})
            return
if __name__=='__main__':
    checksha()
    test()
    print('done',time.process_time())
