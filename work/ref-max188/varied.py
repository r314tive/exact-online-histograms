"""Static redirect mix independent of the changing residual mix."""
from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('oldfit.py'))).items()if not k.startswith('__')})
def vary(b,mixes,tx=Q(2,11),tg=Q(2,11)):
    z=b['z']; env=z['init'].__globals__
    env.update(xx=Q(1,2),theta1=tx,theta2=tx,pi=(0,2,1,3,4))
    src=b['initial'].__globals__
    src['rho']=(0,Q(1,2),Q(1,2),Q(),Q())
    src['theta']=(0,0,tx,tg,tg)
    initial0=b['initial']
    def init(b0,c):
        initial0(b0,c)
        z['initial'](b0,c)
        for i,t in zip((0,3,4),mixes):
            z['reset'](c[153+i],z['rz'](i,t))
    return z['swap'],init
def seek_variants():
    env=runpy.run_path(str(u/'ref-upper188/kfit2.py'))
    b=env['b']
    face=runpy.run_path(str(u/'common/rows.py'))
    base=b.copy()
    for mix in [(1,1,1),(Q(1,2),1,1),(1,Q(1,2),Q(1,2)),(1,1,0),(1,0,0),(Q(1,2),1,0),(0,1,1),(0,0,0)]:
        print('try',*mix,flush=True)
        b['swap'],b['initial']=vary(base,tuple(map(Q,mix)))
        try:fit=env['solve'](face)
        except (ValueError,AssertionError)as e:
            print(type(e),str(e)[:200])
            fit=None
        if fit:
            save('variedfit',{'mix':list(map(str,mix)),'weights':fit})
            return
if __name__=='__main__':
    checksha()
    seek_variants()
    print('done',time.process_time())
