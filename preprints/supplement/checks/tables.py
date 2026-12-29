"""Read the TeX tables and match them to the recalculated certificates."""
from pathlib import Path
from fractions import Fraction as Q
import csv
if not __debug__: raise RuntimeError("Run with assertions enabled")
root=Path('part1')
src=(Path('paper/01-read-complexity.tex')).read_text()
def rows(key):
    body=src.split(r'\label{tab:'+key+'}',1)[1].split(r'\midrule',1)[1].split(r'\bottomrule',1)[0]
    for row in body.split(r'\\'):
        if '&' in row:
            yield [entry.strip().strip('$') for entry in row.split('&')]

with (root/'lp/results.tsv').open() as f:
    data={(int(m),int(k),int(d)):Q(v) for m,k,d,v,c in list(csv.reader(f,delimiter='\t'))[1:]}
verified={}
for row in rows('two'):
    k=int(row[0])
    for m,v in enumerate(row[1:],2):
        if m<=k:
            verified[m,k,k+2]=Q(v)
        else:
            assert v=='---'
for row in rows('lp'):
    k=int(row[0])
    for d,v in enumerate(row[1:],5):
        if v!='---': verified[k,k,d]=Q(v)
assert len(verified)==41 and len(data)==66
for key,v in verified.items():
    assert data[key]==v,(key,v,data[key])
with (root/'lp/replay.tsv').open() as f:
    replay=list(csv.reader(f,delimiter='\t'))[1:]
assert [sum(int(row[j]) for row in replay) for j in (3,4,5)]==[547,76756,141930]
print('PASS 41 table entries, 66 triples, 547 cases, 76756 suffixes and 141930 nodes')
