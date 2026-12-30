"""Run the unchanged joint checker from a Lake environment in another directory.

Lake can return relative library search paths. Anchor them before the
checker enters a fresh working directory. POSIX, Python 3.11 or newer.
"""
from pathlib import Path
import os,sys


def anchor():
    paths=[str(Path(s).absolute()) for s in os.environ.get('LEAN_PATH','').split(os.pathsep) if s]
    if not any((Path(p)/'Mathlib/Algebra/BigOperators/Field.olean').is_file() for p in paths):
        raise SystemExit('Run under lake env with the dependencies from E/F.')
    os.environ['LEAN_PATH']=os.pathsep.join(paths)
    if os.environ.get('LEAN_SRC_PATH'):
        os.environ['LEAN_SRC_PATH']=os.pathsep.join(str(Path(s).absolute())
            for s in os.environ['LEAN_SRC_PATH'].split(os.pathsep) if s)


if __name__=='__main__':
    if len(sys.argv)!=3 or sys.argv[2] not in ('full','smoke') or not __debug__ or sys.version_info<(3,11):
        raise SystemExit('Use lake env python3 -IBS joint/launch.py NEW-DIR full|smoke')
    anchor()
    script=Path(__file__).resolve().with_name('check.sh')
    os.execlp('bash','bash',str(script),sys.argv[1],sys.argv[2])

