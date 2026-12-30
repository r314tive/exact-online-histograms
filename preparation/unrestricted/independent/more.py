"""Additional checks of witness inequalities and selection."""
from pathlib import Path
import runpy
globals().update(runpy.run_path(str(Path(__file__).with_name('check.py'))))
assert (59,3) in pure-selected
print('All groups at 275 histograms',sum(g[1] in keep for g in groups),'vs eligible',len(good),'all branches',len(all_at_keep),'nonpure among them',len(all_at_keep-pure))
assert all(not foot(p)&D for p in pure-selected)
assert all((s[i]+1,-1) in selected and all((s[i],j) in selected for j in J-{i}) for i in I)
print('All 72 outside B have empty edge footprint, all crossing identities use selected branches.')
Ntable=[None,(133,170),(135,174),(137,176),(139,177)]
Mtable=[None,(0,65,62,60),(88,0,71,69),(92,79,0,73),(94,81,76,0)]
Rtable=[None,153,113,110,108]
def defects(combo):
    z={x:add(*((k,DT(b,x)) for k,b in combo)) for x in X}
    return {x:v for x,v in z.items() if M.rem(v)}
for i in I:
    C0={}
    for j in set(A)-{i}:
        p,o=Ntable[i] if j==0 else (Mtable[i][j-1],Mtable[i][j-1]+1)
        vals=defects([(56,(p,-1)),(41,(o,-1))])
        assert len(vals)==3
        assert set(vals)==({n(i,k) for k in J-{i}} if j==0 else {n(i,j)}|{a(i,k) for k in J-{i,j}})
        for k in set(U(j))-{i}:
            x=w(i,*(set(U(j))-{k})); r,t=[v for u,v in vals.items() if u!=x]
            z=vals[x]
            ss=S((o,j),y(i,j)); f=P((o,j),U(j)); g=P((o,k),x)
            M.prove((1,r),(1,t),(-168,one),(-205,ss),(-123,f),(-123,g))
            M.prove((2,r),(2,t),(-1,z),(-369,ss),(-246,f),(-369,g))
    for j in J-{i}:
        o=s[j]
        vals=defects([(-1,(o+h,i)) for h in (3,4,5)])
        C0[j]=defects([(-41,(o,i)),(-15,(o+2,i))])
        assert set(vals)=={n(i,j)}|{a(i,k) for k in J-{i,j}}
        assert set(C0[j])==set(vals)|tstar(j)
        M.prove((1,C0[j][n(i,j)]),(-336,one))
        tau=vals[n(i,j)]
        M.prove((1,tau),*((-1,S((o+h,i),y(i,j))) for h in (3,4,5)))
        for x,l in perms(J-{i,j}):
            ps=add(*((1,P((o+h,i),a(i,x))) for h in (3,4,5)))
            M.prove((1,vals[a(i,x)]),(-1,tau),(3,ps))
            M.prove((45,tau),(45,ps),(-896,one),(-246,P((o,i),a(i,l))),
                (-276,P((o+1,i),a(i,l))),(-552,P((o+1,i),cross(i,j))),(-552,P((o+1,i),U(j))),
                (-552,P((o+1,x),d(i,l))),(-552,P((o+1,l),d(i,x))),
                (-552,S((o+1,j),q(j))),(-15,S((Rtable[j],i),y(i,j))),
                (-15,P((Rtable[j],i),a(i,x))),(-30,P((Rtable[j],i),a(i,l))))
    for x in J-{i}:M.prove(*((1,C0[j][a(i,x)]) for j in J-{i,x}),(-336,one))
print('All block C,F,M,N identities and nonnegative remainder inequalities PASS.')
