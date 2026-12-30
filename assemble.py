"""Assemble the exploratory width calculations in a separate directory."""
import argparse
from pathlib import Path
import shutil
import sys

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('destination', type=Path, help='new directory outside this checkout')
    dst=parser.parse_args().destination.resolve()
    root=Path(__file__).resolve().parent
    if dst.is_relative_to(root) or dst.exists():
        sys.exit('Choose a new directory outside the checkout.')
    src=root/'preparation'
    work=root/'work'
    files={}
    for folder,prefix in [(src/'unrestricted',Path('unrestricted')),
                          (src/'exact',Path('exact')),(work,Path('unrestricted'))]:
        for f in folder.rglob('*'):
            if f.is_symlink():sys.exit('Unexpected symlink')
            if not f.is_file() or f.name=='.DS_Store' or '__pycache__' in f.parts:continue
            key=prefix/f.relative_to(folder)
            if key in files:sys.exit('Overlapping inputs at '+str(key))
            files[key]=f
    dst.mkdir()
    for k,f in files.items():
        out=dst/k
        out.parent.mkdir(exist_ok=True,parents=True)
        with out.open('xb') as stream:stream.write(f.read_bytes())
    print('Assembled',len(files),'inputs for exploratory runs.')

if __name__=='__main__':main()
