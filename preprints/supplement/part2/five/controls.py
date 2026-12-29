"""Damage a witness in memory. All four variants must fail."""
from pathlib import Path
from replay import verify
import gzip
import json
from fractions import Fraction
source=Path(__file__).parent/'zero-10-11111.json.gz'
for case in ('inflate','negative','bad symbol','delete'):
    doc=json.loads(gzip.decompress(source.read_bytes()))
    first=doc['entries'][0]
    if case=='inflate':first[2]=str(Fraction(first[2])+1)
    if case=='negative':first[2]='-1'
    if case=='bad symbol':first[0][0]=42
    if case=='delete':del doc['entries'][0]
    try:
        verify(doc)
    except ValueError as exc:
        print(case,'rejected',exc,sep='\t')
    else:
        raise ValueError(f'accepted corrupted case {case}')
