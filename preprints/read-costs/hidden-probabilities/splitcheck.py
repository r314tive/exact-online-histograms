"""Emit closed Lean certificate modules in dependency order."""
import gzip, io, sys, json
from pathlib import Path
sys.path.insert(0,str(Path(__file__).parent.resolve()))
from kernel import source,save,note,ranges,decideTree
import edges

def data_tree(p,seq,label,ty,N,K,l=0,r=None,ordinary=False):
    if r is None:r=len(seq)
    def go(l,r):
        name=f'{label}{l}r{r}'
        if r-l<=24:
            op="packedRows" if ordinary else "taggedRows"
            expr=f'{op} {N} {K} {l} "'+'|'.join(seq[l:r])+'"'
        else:
            m=(l+r)//2
            left,right=go(l,m),go(m,r)
            expr=f'branch {m} {left} {right}'
        p(f'noncomputable def {name} : Nat → {ty} := {expr}')
        return name
    return go(l,r)

def generate(case,d=10):
    key=f'T{case}_{d}'
    path=Path('kernel')/key
    path.mkdir(parents=True,exist_ok=True)
    note('reading',case,d)
    unit,ps,xs,ids,words,rot=source(case,d)
    N,K=len(ps),len(xs)
    note('import',N,K,len(ids),len(words))
    flags,codes=edges.adapt(ps,xs,ids,words,rot,d,mixed=True)
    z='(Numeric.vec '+' '.join(case)+')'
    modules=[]
    def module(name,deps,fn,compressed=False,imports=()):
        f=io.StringIO()
        def p(*x):print(*x,file=f)
        for mod in imports:p(f'import {mod}')
        for dep in deps:p(f'import kernel.{key}.{dep}')
        p(f'namespace CF6753.Sparse.{key}')
        p('noncomputable section\nset_option maxHeartbeats 32000000\nset_option maxRecDepth 16384')
        result=fn(p)
        p(f'end\nend CF6753.Sparse.{key}')
        file=path/(name+'.lean')
        data=f.getvalue().encode()
        if compressed:
            file=path/(name+'.lean.gz')
            if file.exists():
                if gzip.decompress(file.read_bytes())!=data:raise ValueError(f'changed {file}')
            else:
                save(file,gzip.compress(data,2,mtime=0))
                assert gzip.decompress(file.read_bytes())==data
        else:save(file,data)
        modules.append((name,deps))
        return result

    def params(p):
        p(f'abbrev P := Fin {N}\nabbrev X := Fin {K}')
        p('def off (_ : P) : Nat := 0' if case in ('50000','41000','32000','31100') else 'def off (p : P) : Nat := if 774 ≤ p.val ∧ p.val < 5425 then 5425 else 0')
        p('#print axioms P')
    module('Params',[],params,imports=([] if case=='50000' else ['Tagged','BatchGroups'])+['extras.Storage','Split.Sym','extras.Edges'])
    pieces=[]
    def split(seq,label,ty,num,step):
        def branch(l,r):
            if r-l<=step:
                name=f'Part{label}{l}'
                def snippet(p):
                    value=data_tree(p,seq,label,ty,N,num,l,r,case=='50000')
                    p(f'#print axioms {value}')
                    return value
                pieces.append(name)
                return module(name,['Params'],snippet,True)
            m=(l+r)//2
            return f'(branch {m} {branch(l,m)} {branch(m,r)})'
        return branch(0,len(seq))
    s=split(ps,'r','Atom P',0,4096)
    v=split(xs,'n','Context P X',K,2048)
    def data(p):
        p(f'noncomputable def tab : Plan {N} {K} where')
        p(f'  u := {unit}\n  D := {d}\n  root := 0')
        p(f'  atom i := {s} i.val\n  node i := {v} i.val')
        p(f'theorem h0 : tab.tab.rootOK {z} {d} = true := by decide +kernel')
        p('#print axioms h0')
    module('Data',pieces,data)

    def series(label,n,formula,b,per,dep):
        names=[]
        refs=[]
        for l in range(0,n,per):
            r=min(l+per,n)
            mod=label+str(l)
            def proof(p):
                step=2 if label.startswith("Swap") and l<5425 else b
                if case=='50000':
                    result=ranges(p,r,label,formula,step,l)
                    p(f'#print axioms {result}')
                    return result
                cap=6 if step==2 else step
                result=f'{label}{l}r{r}'
                p(f'prove_groups {result} {l} {r} {step} {cap} {formula}')
                p(f'#print axioms {result}')
                return result
            refs.append(module(mod,[dep],proof))
            names.append(mod)
        def allof(p):
            ans=f'cover{label}'
            a=refs[0]
            for t in refs[1:]:a=f'(Batch.join _ {a} {t})'
            p(f'theorem {ans} : Batch.Block {formula} 0 {n} := {a}')
            p(f'#print axioms {ans}')
            return ans
        return module(label+'All',names,allof)
    hp=series('hP',N,'tab.tab.goodP',30,1024,'Data')
    factors=[]
    for j,vs in sorted(ids.items()):
        def action(p):
            assert N <= 1048576
            step=256
            blocks=[hex(sum(y<<(20*a) for a,y in enumerate(vs[l:l+step]))) for l in range(0,N,step)]
            lbl=decideTree(p,blocks,f'map{j}_','Nat',limit=4)
            p(f'noncomputable def s{j} (i : P) : P := Data.index {N-1} ((({lbl} (i.val / {step})) >>> (20*(i.val % {step}))) &&& 1048575)')
            a0=ranges(p,N,f'ii{j}_',f'(Auto.twice s{j})',100)
            p(f'theorem inv{j} : Function.Involutive s{j} := Auto.involutive {a0}')
            p(f'def good{j} := Split.quick tab off {j} {j+1} s{j} inv{j} (Whole.compile Shuffle.plan{j})')
            p(f'#print axioms inv{j}')
        module(f'Action{j}',['Data'],action)
        h=series(f'Swap{j}_',N,f'good{j}',12,768,f'Action{j}')
        factors.append((j,h))
    def group(p):
        for j,h in factors:
            p(f'def gen{j} : Auto.group tab.tab := Split.quickGen tab off inv{j} Shuffle.plan{j}_valid Whole.regular{j} rfl {h}')
        for i,word in enumerate(words):
            p(f'def g{i} : Auto.group tab.tab := '+(' * '.join(f'gen{j}' for j in word) or '1'))
        v=decideTree(p,rot,'orient','(A → Auto.group tab.tab)')
        p(f'def w (i : X) := {v} i.val')
        edges.emit(p,flags,codes)
        p('#print axioms w')
    module('Group',[f'Swap{j}_All' for j,h in factors],group)
    hx=series('hX',K,'(Auto.Coded.rep tab w edgeCode)',1,32,'Group')
    def closing(p):
        p(f'theorem win : Horizon.Has {z} {d} := Auto.Coded.done tab w edgeCode _ _ h0 {hp} {hx}')
        p('#print axioms win')
    module('Result',['hPAll','hXAll'],closing)
    save(path/'modules.json',json.dumps(modules).encode())
    note('prepared',key,len(modules),sum(f.stat().st_size for f in path.glob('*.lean')))
    return path,modules
