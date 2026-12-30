"""Run nice -n 15 python3 -IBS verify.py. Uses only integer decisions."""
from pathlib import Path
import struct,sys,zlib
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from chart import *
def verify():
    cur=0;cells=0;boxes=0;margin=R*R
    proof=zlib.decompress((here/'weights.z').read_bytes())
    for lo,hi in ranges():
        data=chart(lo,hi);cells+=1
        todo=[(PLO,PHI,0,J)]
        while todo:
            box=todo.pop()
            if box[0]>box[3]:continue
            opcode=proof[cur:cur+1];cur+=1
            if opcode==b'S':todo.extend(children(box));continue
            assert opcode==b'W'
            weights=struct.unpack_from('>3Q',proof,cur);cur+=24
            e=upper(data,box,weights)
            assert e<0,(lo,hi,box,e)
            margin=min(margin,-e);boxes+=1
    assert cur==len(proof)
    print('PASS n=33..48. T intervals',cells,'closed rectangles',boxes)
    print('strict margin at least',margin,'/',R*R)
if __name__=='__main__':verify()
