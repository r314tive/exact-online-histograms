"""Refit the original symmetric residual convention with movable middle skips."""
from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('testfit.py'))).items()if not k.startswith('__')})
def old(b,omit,t,tx=Q(2,11),tg=Q(2,11)):
    z=b['z']; env=z['init'].__globals__
    env.update(xx=t,theta1=tx,theta2=tx,pi=(0,2,1,3,4))
    src=b['initial'].__globals__
    src['rho']=(0,Q(1,2),Q(1,2),Q(),Q())
    src['theta']=(0,0,tx,tg,tg)
    initial0=b['initial']
    def init(b0,c):
        initial0(b0,c)
        z['initial'](b0,c)
        c[158],c[omit]=c[omit],c[158]
    return z['swap'],init
def kenv():
    code=(u/'ref-upper188/kfit.py').read_text().replace('l!=158 and not 162','not 162')
    code=code.replace("    names.append(('K',s,0))","    names.append(('K',s,0))\n    if s in [133,135,137,139]:\n        eqs.append({Kvars[s][0]:1,len(names):1,-1:Q(-16)})\n        names.append(('C',s,0))")
    z={'__file__':str(u/'ref-upper188/kfit.py'),'__name__':'kov'}
    exec(code,z)
    return z
def seek_old():
    env=kenv()
    b=env['b']
    face=runpy.run_path(str(u/'common/rows.py'))
    base=b.copy()
    for opt in [(158,Q(1,2)),(161,Q(1,2)),(160,Q(1,2)),(159,Q(1,2)),(161,Q(1,2),Q(2,11),Q()),(161,Q(1,2),Q(2,11),Q(1,3)),(158,Q(1,2),Q(2,11),Q()),(161,Q(1,2),Q(1,3),Q(2,11))]:
        print('try',*opt,flush=True)
        b['swap'],b['initial']=old(base,*opt)
        try:fit=env['solve'](face)
        except (ValueError,AssertionError)as e:
            print(type(e),str(e)[:200])
            fit=None
        if fit:
            save('fullfit',{'omit':opt[0],'par':list(map(str,opt[1:])),'weights':fit})
            return
if __name__=='__main__':
    checksha()
    seek_old()
    print('done',time.process_time())
