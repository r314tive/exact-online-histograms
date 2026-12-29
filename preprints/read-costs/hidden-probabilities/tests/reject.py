"""Verify that the grouped proof builder cannot certify a false entry."""
import subprocess

source = """import BatchGroups
namespace CF6753.Sparse.Tests
def impossible (i : Fin 16) := i.val != 8
prove_groups badWitness 0 16 2 6 impossible
end CF6753.Sparse.Tests
"""
r = subprocess.run(['lean','--exitOnPanic','-t0','-j1','-s65536',
                    '-DElab.async=false','-DwarningAsError=true','--stdin'],
                   input=source,capture_output=True,text=True)
report = r.stdout+r.stderr
if (r.returncode!=1 or '(kernel) application type mismatch' not in report or
        'Batch.run impossible 8' not in report):
    raise RuntimeError(f'unexpected result of negative control {r.returncode}\n{report}')
print('PASS kernel rejected the false interval at index 8')
