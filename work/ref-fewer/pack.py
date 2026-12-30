exec(open('axes.py').read().rsplit("if __name__",1)[0])
import json
def by_eight(m):
    for k in (m,rotate_mask(m),rotate_mask(rotate_mask(m))):
        s=sizes(k)
        if max(s)!=2 or min(s)==0:continue
        L=[q for q,d in zip(cells,s)if d==2]+[(1,1)]
        M=[q for q,d in zip(cells,s)if d==1]
        possible=all(conicrank([q+(1,)for q in L+[y]])>len(L)for y in M)
        qmarks=[Q0[i]for i in bits(k)if Q0[i][1:3]in M]
        if possible and len(rref(qmarks)[1])==4:return True
    return False
def addition(fun):
    # Unique polynomial of individual degree <=2 on the ternary cube via
    # reduced monomial interpolation for this degree-three polynomial.
    K=ker([row+[fun(*p)] for row,p in zip(E,P)])
    assert len(K)==1 and abs(K[0][-1])==1
    return [-a//K[0][-1]for a in K[0][:-1]]
sol=json.load(open('sol3.json'))
sol.update(json.load(open('short.json')))
sol['32767']=[-1,1,1,addition(lambda x,y,z:-evalh((x,y,z))-2*(y+1)*x*(x+1)),2,addition(lambda x,y,z:evalh((x,y,z))+(y+1)*x*(x+1))]
small={str(m):sol[str(m)]for n in range(15,8,-1) for m in reps(n)if not anyaxis(m) and not by_eight(m)}
with open('witnesses.json','x')as file:
    file.write('{\n'+',\n'.join('  '+json.dumps(k)+':'+json.dumps(v,separators=(',',':'))for k,v in small.items())+'\n}\n')
print('witness count',len(small))
