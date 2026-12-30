from pathlib import Path
import runpy,os,sys
assert __debug__ and os.nice(0)>=15
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('opt.py'))).items()if not k.startswith('__')})
def test(z):
 e=runpy.run_path(str(u/'confined188/model.py'))['model'](F(14))
 e['atoms'][188]=Counter({'P0114':F(1)})
 e['atoms'][18]=Counter({'S00114':3/(4+z),'P0011':1/(4+z)})+Counter({'P0114':z/(4+z)})
 e['cross'].add('P0114')
 e['build']()
 opt=solve(e)
 for i in '234':
    obj=target(e,i)
    print('target',i,obj)
    val,out=opt(obj,True)
    summ(e,out)
    if val>20:save(out,'rotate-'+str(z).replace('/','_')+'-'+i)
if __name__=='__main__':test(F(sys.argv[1]))
