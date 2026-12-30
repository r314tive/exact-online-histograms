from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('strong.py'))).items()if not k.startswith('__')})
def all_histories():
    histories={y:{l:Q(1)} for l,y in enumerate(Y)}
    for step,layer in enumerate(layers[:2],6):
        new={}
        for word,prob in histories.items():
            for j,letter in enumerate(A,1):
                p=defaultdict(Q)
                for l,w in prob.items():
                    for z in [0,j]:
                        for k,v in layer[l][1][z].items():p[k]+=w*v
                new[word+letter]=dict(p)
        histories=new
    return histories
def dep(rows,cols):
    basis={}
    for word,row in rows.items():
        p={l:val for l,val in row.items()if l in cols}
        while p:
            k=min(p)
            t=p[k]
            if k not in basis:
                basis[k]={l:v/t for l,v in p.items()}
                break
            for l,y in basis[k].items():
                p[l]=p.get(l,0)-t*y
                if not p[l]:del p[l]
    for k in cols:
        if k not in basis:
            v={k:Q(1)}
            for l in sorted(basis,reverse=True):
                x=-sum(a*v.get(i,0)for i,a in basis[l].items())
                if x:v[l]=x
            print(k,*('%u=%s'%(l,a)for l,a in sorted(v.items())))
if __name__=='__main__':
    hist=all_histories()
    dep(hist,range(153,187))
