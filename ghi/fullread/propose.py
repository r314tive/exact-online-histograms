"""Propose the three averages for each orbit. Lean checks all edges and signs.

Run in this directory with one new empty output directory as argument.
All fractions use standard arbitrary-precision integers.
"""
from pathlib import Path
from fractions import Fraction as F
import runpy
import sys
import json

script=runpy.run_path(str(Path(__file__).with_name('forced.py')))
optimize,layers,classes,order,add,rhs,C=[script[k] for k in ('optimize','layers','classes','order','add','rhs','C')]


def tag(x):
    return ''.join(map(str,x))


def vec(x):
    return '!['+','.join(map(str,x))+']'


def ternary(items):
    if not items:
        return '(-4,-4)'
    h=len(items)//2
    k,v=items[h]
    return ('(if i = '+str(k)+' then '+v+' else\n   if i < '+str(k)+' then '+
            ternary(items[:h])+' else '+ternary(items[h+1:])+')')


def pair(v,w):
    return '('+str(v)+','+str(w)+')'


def rat(x):
    return '('+str(x)+')'


def child(f,x,i):
    j=max(k for k in range(i,5) if f[k]==f[i] and x[k]==x[i])
    y=add(x,j)
    if order(f,add(x,i))!=y:
        raise ArithmeticError('unordered')
    return j,y


def row(f,result):
    stem='S'+tag(f)
    mean,g,_,_=result['mean']
    peak,h,_,_=result['peak']
    table=sorted((sum(6**(15*a+b) for a,b in zip(f,z,strict=True)),pair(g[z],h[z])) for z in g)
    if len(set(i for i,_ in table))!=len(g) or max(g.values())>1:
        raise ArithmeticError('price table')
    lines=['import ForcedHead','','namespace Draws.Cylinder.'+stem,'open Five',
           'set_option maxHeartbeats 1500000','set_option maxRecDepth 8192','',
           'private def r : Rules := fun i =>','  '+ternary(table),'',
           'private def p : X := '+vec(f),'']
    names={}
    values={}
    for k,batch in enumerate(reversed(layers(f))):
        for x in batch:
            name='s'+str(len(names))
            names[x]=name
            if k==0:
                a,b=g.get(x,F(-4)),h.get(x,F(-4))
                val=[a*rhs(x)/C,b*rhs(x)/C,max(F(),b)]
                body=['  close_leaf (by decide +kernel)']
            else:
                edges=[child(f,x,i) for i in range(5)]
                val=[sum(values[t][j] for _,t in edges)/5 for j in range(3)]
                body=['  close']
                for i,(l,t) in enumerate(edges):
                    body.append(f'    (child {l} {names[t]} (by decide +kernel) (by decide +kernel))')
                body.append('    (by decide +kernel)')
            values[x]=val
            lines.append(f'private theorem {name} : Sheet r p {k} {vec(x)} '+' '.join(map(rat,val))+' :=')
            lines.extend(body+[''])
    a,b,c=values[f]
    if a!=mean or b/c!=peak:
        raise ArithmeticError('wrong root')
    lines.extend([f'theorem quote : root {vec(f)} {rat(a)} {rat(peak)} :=',
                  '  root_make '+names[f]+' (by decide +kernel)','',
                  'end Draws.Cylinder.'+stem,''])
    return '\n'.join(lines),len(names)


def head(answers):
    blank=(0,)*5
    lines=['import Quote'+tag(f) for f in classes]
    lines+=['','namespace Draws.Cylinder','open Five CF6753','']
    names={}
    val={}
    for j in range(5,-1,-1):
        for x in layers(blank)[j]:
            t='q'+str(len(names))
            names[x]=t
            if j==5:
                val[x]=answers[x]['mean'][0]
                body=['  ⟨_, S'+tag(x)+'.quote⟩']
            else:
                edges=[child(blank,x,i) for i in range(5)]
                val[x]=sum(val[y] for _,y in edges)/5
                body=['  front_close']
                for i,(l,y) in enumerate(edges):
                    body.append(f'    (front_child {l} {names[y]} (by decide +kernel))')
                body.append('    (by decide +kernel)')
            lines+=[f'private theorem {t} : front {5-j} {vec(x)} {rat(val[x])} :=',*body,'']
    lines+=['theorem combined_head : front 5 0 '+rat(val[blank])+' := by',
            '  rw [show (0 : X) = ![0,0,0,0,0] by decide +kernel]',
            '  exact '+names[blank],'','end Draws.Cylinder','']
    return '\n'.join(lines),len(names)


def render(out):
    answers={}
    cert={}
    count=0
    for f in classes:
        result=optimize(f)
        answers[f]=result
        body,k=row(f,result)
        count+=k
        (out/('Quote'+tag(f)+'.lean')).write_text(body,encoding='utf-8')
        cert[tag(f)]={key:{'value':str(v),'dual':{' '.join(map(str,x)):str(p) for x,p in g.items()},
                           'primal':{' '.join(map(str,x)):str(p) for x,p in rec.items()}}
                      for key,(v,g,rec,_) in result.items()}
    text,k=head(answers)
    (out/'QuoteHead.lean').write_text(text,encoding='utf-8')
    data=json.dumps(cert,sort_keys=True,indent=2)+'\n'
    return count,k,data


if __name__=='__main__':
    dest=Path(sys.argv[1])
    if len(sys.argv)!=2 or not __debug__ or not dest.is_dir() or any(dest.iterdir()):
        raise SystemExit('Use a new empty directory.')
    n,k,receipt=render(dest)
    (dest/'deletion.json').write_text(receipt,encoding='ascii')
    print(n,k,len(receipt))
