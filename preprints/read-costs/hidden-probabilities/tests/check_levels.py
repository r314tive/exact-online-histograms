"""Check the exact roster of local theorem dependency reports."""
import re
from pathlib import Path
import subprocess as sp
names=re.findall(r'^#print axioms ([A-Za-z0-9._]+)$',Path('LevelsAudit.lean').read_text(),re.M)
if len(names)!=len(set(names)) or len(names)!=24:raise ValueError('incomplete local roster')
r=sp.run(['lean','--exitOnPanic','-t0','-j1','-s65536','-DElab.async=false',
          '-DwarningAsError=true','LevelsAudit.lean'],stdout=sp.PIPE,text=True)
print(r.stdout,end='',flush=True)
r.check_returncode()
standard={'propext','Quot.sound','Classical.choice'}
seen=[]
for line in r.stdout.splitlines():
    m=re.fullmatch(r"'([A-Za-z0-9._]+)' depends on axioms: \[([^\]]*)\]",line)
    if m:
        name,group=m.groups()
        if set(map(str.strip,group.split(',')))!=standard:raise ValueError(line)
        seen.append(name)
    elif line=="'OrbitCost.factor' does not depend on any axioms":
        seen.append("OrbitCost.factor")
if seen!=names:raise ValueError(f'wrong dependency reports {seen}')
print('PASS level theorem audit',len(seen))
