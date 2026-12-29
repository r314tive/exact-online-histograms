"""Write closed Lean checks. Each proof reduces one row of the triangular test."""
from pathlib import Path
import sys
import hashlib, json
from concurrent.futures import ThreadPoolExecutor
import subprocess as sp
import time,os
def path(name):return Path('Bounds')/(name+'.lean')

def files(D):
    n={14:1065,15:1210}[D]
    env=f'CF6753.Space.Joint.H{D}'
    hdr=f'''namespace {env}
open Sparse
set_option maxHeartbeats 128000000
set_option maxRecDepth 8192
'''
    parts=[]
    def node(l,r):return f'check{l}to{r}'
    def branch(l,r,text):
        if r==l+1:proof='Batch.leaf _ (by decide +kernel)'
        else:
            mid=(l+r)//2
            proof=f'Batch.join _ {branch(l,mid,text)} {branch(mid,r,text)}'
        text.append(f'theorem {node(l,r)} : Batch.Block (system.good {D}) {l} {r} := {proof}')
        return node(l,r)
    imports=[]
    def split(l,r,main):
        if r-l<=48:
            name=f'Rows{D}At{l}'
            lines=[f'import Bounds.Columns{D}',hdr]
            branch(l,r,lines)
            lines.append(f'end {env}')
            parts.append(name)
            imports.append(f'import Bounds.{name}')
            path(name).write_text('\n'.join(lines)+'\n')
        else:
            mid=(l+r)//2
            proof=f'Batch.join _ {split(l,mid,main)} {split(mid,r,main)}'
            main.append(f'theorem {node(l,r)} : Batch.Block (system.good {D}) {l} {r} := {proof}')
        return node(l,r)
    main=[]
    top=split(0,n,main)
    main.append(f'''
theorem masked : system.lines.all (Line.fits system.mask) = true := by decide +kernel

theorem tightStates{D} {{S : Type}} [Fintype S] (p : Policy Numeric.A Ans S)
    (hl : p.legal) (he : p.exactThrough (boxLaw 5 5) {D})
    (hz : Minimax.worst (boxLaw 5 5) {D} p = 0) : {n} ≤ Fintype.card S :=
  system.lower (by decide : {D} ≤ 15) masked {top} p ⟨hl,he,hz⟩

#print axioms tightStates{D}
end {env}''')
    conclusion=f'Tight{D}'
    path(conclusion).write_text('\n'.join([*imports,hdr,*main])+'\n')
    return parts,conclusion

def run(D,workers):
    assert 1<=workers<=8 and D in (14,15)
    parts,last=files(D)
    root=Path('lib/Bounds')
    def task(name):
        start=time.monotonic()
        stored=root/(name+'.olean')
        assert not stored.exists(),name
        cmd=['lean','--exitOnPanic','-t0','-j1','-s65536','-DElab.async=false',
             '-DwarningAsError=true','-o',str(stored),str(path(name))]
        p=sp.run(cmd,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
        if p.stdout:print(p.stdout,end='',flush=True)
        if p.returncode:raise SystemExit(f'failed {name} with exit {p.returncode}')
        if name==last:
            import re
            h=re.findall(r"'CF6753.Space.Joint.H"+str(D)+r".tightStates"+str(D)+r"' depends on axioms: \[([^\]]*)\]",p.stdout)
            assert len(h)==1 and set(h[0].split(', '))=={'propext','Quot.sound','Classical.choice'}
        print('CHECKED',name,hashlib.sha256(path(name).read_bytes()).hexdigest(),
              int(time.monotonic()-start),'seconds',time.strftime('%FT%T%z'),flush=True)
    with ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(task,parts))
    task(last)
    print('PASS tight state bound',D,len(parts),'intervals',flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
