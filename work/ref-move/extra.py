from pathlib import Path
import runpy,os,sys
assert __debug__ and os.nice(0)>=15
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('opt.py'))).items()if not k.startswith('__')})
def test(extra):
 e=runpy.run_path(str(u/'confined188/model.py'))['model'](F(14))
 for i,x in enumerate(extra.split(','),188):e['atoms'][i]=Counter({x:F(1)})
 e['cross'].update(extra.split(','))
 e['build']()
 opt=solve(e)
 for i in '234':
    obj=target(e,i)
    print('target',i,obj)
    val,out=opt(obj)
    summ(e,out)
    if val>20:save(out,'extra-'+extra+i)
if __name__=='__main__':test(sys.argv[1])
