from math import sqrt
def res(B,x,y,theta,mode=0,printing=False):
    T=134+mode*(276-B)/4
    D=254-T
    t=sqrt(1-(x+y)/B)
    ux=sqrt(1-x/T)
    uy=sqrt((D-y)/(D+12))
    vx=sqrt(x/T)
    vy=sqrt(y/(B-T))
    G=B*(1+t)
    J=260+T*ux+(D+12)*uy
    H=vx*T+vy*(B-T)
    f=(12*(2+2*sqrt(2))+2*(G+H))/(B+24)
    ct=(vx-vy)+(1-theta)*(ux+1/ux-uy-1/uy)
    if printing: print('T,D,t,ux,uy,vx,vy',T,D,t,ux,uy,vx,vy,'gap T',ct,'objective',f,'Y bound',J-T*(1+ux)-(B-T)*(1+sqrt(1-y/(B-T))))
    return (G-J,1/vx-theta/t-(1-theta)/ux,1/vy-theta/t-(1-theta)/uy,f-vy-theta*(2+t+1/t)+mode*ct/4)
def run(mode):
    p=[258.9,68 if mode else 67,61,.95]
    for _ in range(10):
        r=res(*p,mode)
        cols=[]
        for i in range(4):
            q=p.copy()
            q[i]+=1e-5
            v=res(*q,mode)
            cols.append([(x-y)*1e5 for x,y in zip(v,r)])
        a=[list(row) for row in zip(*cols,r)]
        for i in range(4):
            a[i]=[v/a[i][i] for v in a[i]]
            for j in range(4):
                if i!=j:a[j]=[x-a[j][i]*y for x,y in zip(a[j],a[i])]
        p=[x-row[-1] for x,row in zip(p,a)]
    print(p,res(*p,mode,True))
if __name__=='__main__':
    run(0);run(1)
