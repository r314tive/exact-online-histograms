from contextlib import contextmanager
from pathlib import Path
import subprocess,sys
@contextmanager
def from_packed(path):
    name=path.name.removesuffix('.json.gz')+'.d15f'
    cmd=[sys.executable,'-IBS',str(Path(__file__).with_name('verify_fold.py')),str(path.parent),'--stdout',name]
    with subprocess.Popen(cmd,stdout=subprocess.PIPE,text=True,encoding='ascii') as child:
        with child.stdout as f:
            yield f
        if child.wait()!=0:
            raise ValueError('bad D15 data')
