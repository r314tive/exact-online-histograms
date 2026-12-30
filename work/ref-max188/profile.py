from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('replay.py'))).items() if not k.startswith('__')})
alt='--alt' in sys.argv
layers=affine_document(U/('ref-max188/altbase.json.gz' if alt else 'ref-upper188/maximum.json.gz'))
EI={1:167,2:172,3:177,4:182}
wt={1:212,2:(324 if alt else 290),3:324,4:324}
def W(i,o):return 540 if o else wt[i]
def vtx(a,w,p=1):return tuple(w*dot(a,p,q) for q in range(1,5))
def tstr(a):return ' '.join(map(str,a))
if __name__=='__main__':
    for i,base in EI.items():
        for off in (0,1):
            wt0=W(i,off)
            l=base+off
            out=layers[2][l][0]
            print('ROW',i,'label',l,'weight',wt0)
            for y,x in out[0].items():
                print('S',y,tstr(vtx(x,wt0)))
            prep=prepare(out)
            for v,x in sorted(prep.items()):
                print('P',v,tstr(vtx(x,wt0)))
            for j,row in enumerate(out[1:]):
                for y,x in sorted(row.items()):
                    v=y.replace(str(j),'',1)
                    a=diff(x,prep.get(v,Z))
                    if a!=Z:print('F',j,v,tstr(vtx(a,wt0)))
            print('p-dependent',[(j,y,tstr(x)) for j,row in enumerate(out,-1) for y,x in row.items() if any(x[1:4])])
