"""Only a successfully completed child can certify its stream."""
from contextlib import contextmanager
from pathlib import Path
import subprocess,sys

@contextmanager
def from_packed(path):
    case=path.name.split('-')[1]
    codec=Path(__file__).resolve().parents[1]/'codec'/'unmix.py'
    cmd=[sys.executable,'-IBS',str(codec),'--stdout',case]
    with subprocess.Popen(cmd,stdout=subprocess.PIPE,text=True,encoding='ascii') as child:
        with child.stdout as f:
            yield f
        if child.wait()!=0:
            raise ValueError('bad D15V3 data')
