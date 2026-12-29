"""Negative controls. No changes are made to the stored certificates."""
from fractions import Fraction as Q
import json
from model import model
from replay import check_case
from verify import unpack, DATA, verify, require

def reject(test, reason):
    try:
        test()
    except ValueError as exc:
        require(reason in str(exc), f"unexpected error {exc}")
        print("rejected",exc)
    else:
        raise ValueError(f"failed to reject {reason}")

# In this artificial example all fully read residual masses are nonnegative,
# despite a negative mass for a partially inspected transcript.
c=(1,1)
cols,rows=model(c,2)
idx={v:i for i,v in enumerate(cols)}
bad=[[0,'1'],[idx[((-1,),(1,1))],'1/3'],
     [idx[((-1,0),(2,0))],'-1/6'],[idx[((-1,0),(1,1))],'1/2'],
     [idx[((-1,1),(1,1))],'1/3']]
reject(lambda: check_case(c,2,bad), 'negative primal')
reject(lambda: verify(rows,unpack(len(cols),bad),[Q(0)]*len(rows)), 'negative primal')
# The budget is exactly zero in this second signed example.
signed=[[1,'2/3'],[2,'-1/6'],[3,'1/6'],[4,'1/6'],[5,'-1/6'],[10,'2/3']]
reject(lambda: check_case(c,2,signed), 'negative primal')
reject(lambda: verify(rows,unpack(len(cols),signed),[Q(0)]*len(rows)), 'negative primal')
doc=json.loads((DATA/'2-2-7.json').read_text())
rec=next(v for v in doc['cases'] if v['c']==[1,1])
cols,rows=model(c,5)
x=unpack(len(cols),rec['x'])
y=unpack(len(rows),rec['y'])
assert verify(rows,x,y)==Q(25,168)
eps=Q(1,10**18)
reject(lambda: verify(rows,[x[0]+eps]+x[1:],y),'objectives differ')
reject(lambda: verify(rows,[x[0]-eps]+x[1:],y),'primal inequality')
reject(lambda: verify(rows,x,[v*(1-eps) for v in y]),'objectives differ')
j=next(i for i,row in enumerate(rows) if row[0]=='>=')
y[j]=-eps
reject(lambda: verify(rows,x,y),'negative dual')
print("PASS 8 negative controls")
