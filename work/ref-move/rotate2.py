from pathlib import Path
import runpy,os,sys
assert __debug__ and os.nice(0)>=15
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('opt.py'))).items()if not k.startswith('__')})
def test(z):
 e=runpy.run_path(str(u/'confined188/model.py'))['model'](F(14))
 for i in z:
    f=e['atoms'][i].copy()
    f.pop('P0114')
    e['atoms'][i]=Counter({k:v/sum(f.values()) for k,v in f.items()})
 e['atoms'][188]=Counter({'P0114':F(1)})
 e['cross'].add('P0114')
 e['build']()
 opt=solve(e)
 for i in '234':
    obj=target(e,i)
    print('target',i,obj)
    val,out=opt(obj)
    summ(e,out)
    if val>20:save(out,'rotate2-'+'_'.join(map(str,z))+'-'+i)
if __name__=='__main__':test(tuple(map(int,sys.argv[1:])))
