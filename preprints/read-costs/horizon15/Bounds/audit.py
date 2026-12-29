"""Verify the four final axiom reports and every generated interval proof."""
from pathlib import Path
import re
import hashlib

expected={f'CF6753.Space.{name}' for name in
          ('Five.states14','Five.states15','Joint.H14.tightStates14','Joint.H15.tightStates15')}
text=Path('audit.log').read_text()
facts=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text)
if not (len(facts)==4 and {a for a,_ in facts}==expected and
        all(set(names.split(', '))=={'propext','Quot.sound','Classical.choice'} for _,names in facts)):
    raise ValueError(f'wrong axiom reports {facts}')
for d in (14,15):
    log=Path(f'tight{d}.log').read_text()
    seen=set()
    for name,digest in re.findall(r'^CHECKED (\S+) ([a-f0-9]{64}) ',log,flags=re.M):
        assert name not in seen
        assert hashlib.sha256(Path('Bounds',name+'.lean').read_bytes()).hexdigest()==digest
        assert Path('lib','Bounds',name+'.olean').is_file()
        seen.add(name)
    assert len(seen)==33 and f'Tight{d}' in seen
    assert f'PASS tight state bound {d} 32 intervals' in log
print('PASS four state bounds, 64 checked intervals and standard axiom reports')
