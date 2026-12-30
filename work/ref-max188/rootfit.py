from math import sqrt
def res(B,x,y,eta,beta,e,mode=0,printing=False):
    T=134+e+mode*(276-B+e)/4
    D=254+e-T
    t=sqrt(1-(x+y)/B)
    ux=sqrt(1-x/T)
    uy=sqrt((D-y)/(D+12))
    vx=sqrt(x/T)
    vy=sqrt(y/(B-T))
    z=sqrt((x+y-e)/(B-e))
    G=B*(1+t)
    J=260+e+T*ux+(D+12)*uy
    H=vx*T+vy*(B-T)
    f=(12*(2+2*sqrt(2))+2*(G+H))/(B+24)
    cx=(1-eta)*(2+ux+1/ux)+(1-beta)*(vx-vy)
    cy=(1-eta)*(2+uy+1/uy)
    cb=eta*(2+t+1/t)+beta*z+(1-beta)*vy
    ce=cx-beta*(2+z+1/z)
    if printing: print('T,D,t,ux,uy,vx,vy,z',T,D,t,ux,uy,vx,vy,z,'gap T',cx-cy,'objective',f)
    return (G-J,(1-beta)/vx+beta/z-eta/t-(1-eta)/ux,(1-beta)/vy+beta/z-eta/t-(1-eta)/uy,f-cb+mode*(cx-cy)/4,ce+mode*(cx-cy)/4,(B-e)*z-e-H)
def run(mode):
    p=[258.9,68 if mode else 67,61,.95,.05,.0001]
    for _ in range(10):
        r=res(*p,mode)
        cols=[]
        for i in range(len(p)):
            q=p.copy()
            q[i]+=1e-5
            v=res(*q,mode)
            cols.append([(x-y)*1e5 for x,y in zip(v,r)])
        a=[list(row) for row in zip(*cols,r)]
        for i in range(len(p)):
            a[i]=[v/a[i][i] for v in a[i]]
            for j in range(len(p)):
                if i!=j:a[j]=[x-a[j][i]*y for x,y in zip(a[j],a[i])]
        p=[x-row[-1] for x,row in zip(p,a)]
    print(p,res(*p,mode,True))
if __name__=='__main__':
    run(0);run(1)
