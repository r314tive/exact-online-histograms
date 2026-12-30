#include "tangent.hpp"
struct twotang {
    mat Y,Z,F,H;
    int i,j,k;
    Point w;
    config& cfg;
    twotang(config& C):cfg(C){}
    bool init(Point W,form Q[3],I q[3],int I0){
        w=W;i=I0;j=(i+1)%3;k=(i+2)%3;
        mat M[3];
        for(int p=0;p<3;p++){
            int y=(p+1)%3,z=(p+2)%3;
            I a=q[p]*cfg.h[p],b=pol(Q[p],w,cfg.h[p]*cfg.T[y]-cfg.h[y]*cfg.T[p]),c=pol(Q[p],w,cfg.h[p]*cfg.T[z]-cfg.h[z]*cfg.T[p]),d=pol(Q[p],w,w)/2*cfg.h[p];
            M[p]=primitive(mat{-b,-d,a,c});
            for(auto v:M[p])if(abs(v)>40000)return false;
            if(p!=i&&M[p][0]*M[p][3]==M[p][1]*M[p][2])return false;
        }
        Y=M[k];Z={M[j][3],-M[j][1],-M[j][2],M[j][0]};
        F={};H={};
        auto f=M[i];
        for(int u=0;u<=1;u++)for(int v=0;v<=1;v++){
            I ny=Y[u],dy=Y[u+2],nz=Z[v],dz=Z[v+2];
            F[2-u-v]+=f[2]*ny*nz-f[0]*ny*dz+f[3]*dy*nz-f[1]*dy*dz;
            H[2-u-v]+=cfg.h[j]*ny*dz+cfg.h[k]*dy*nz;
            H[3-u-v]+=cfg.h[i]*dy*dz;
        }
        F=primitive(F);H=primitive(H);
        for(auto u:F)if(abs(u)>100000000)return false;
        for(auto u:H)if(abs(u)>100000000)return false;
        return H[3]&&F!=mat{};
    }
    bool out(range t){
        range x[3];x[i]=t;
        if(t.lo<-(II(1)<<60)||t.hi>(II(1)<<60))return false;
        for(int p:{j,k}){
            mat &m=p==j?Y:Z;
            II a=m[0]*t.lo+sc*m[1],b=m[0]*t.hi+sc*m[1],c=m[2]*t.lo+sc*m[3],d=m[2]*t.hi+sc*m[3];
            if(!c||!d||(c<0)!=(d<0))return false;
            auto L=bounds(a*sc,a*sc,c),R=bounds(b*sc,b*sc,d);
            x[p]={min(L.lo,R.lo),max(L.hi,R.hi)};
        }
        return !inside(cfg,w,x);
    }
    int transverse(I n,I d){
        if(!out(bounds(n*sc,n*sc,d)))return 0;
        I r=F[2]*n*n+F[1]*n*d+F[0]*d*d;
        I h=(H[3]*n+H[2]*d)*n*n+H[1]*n*d*d+H[0]*d*d*d;
        if(!h||!r)return 0;
        auto determinant=[&](int p,int q)->II{return II(F[p])*H[q]-II(F[q])*H[p];};
        II a=-II(H[3])*r;
        II b=determinant(2,1)*n*d+determinant(2,0)*d*d-II(H[3])*n*(F[1]*n+F[0]*d);
        II c=determinant(1,0)*d*d+determinant(2,0)*n*d-II(H[3])*F[0]*n*n;
        auto big=[](II v){return v>1000000000000000000LL||v< -1000000000000000000LL;};
        if(big(a)||big(b)||big(c))return 0;
        auto poly=primitive(triple{I(a),I(b),I(c)});a=poly[0];b=poly[1];c=poly[2];
        II delta=b*b-4*a*c;
        if(delta<0)return 1;
        if(delta>=(II(1)<<85))return 0;
        II u=isqrt(delta*sc*sc);
        for(int sign:{-1,1}){
            II p=-b*sc+u*sign;
            if(!out(bounds(p-1,p+1,2*a)))return 0;
        }
        return 2;
    }
};
int search2(config&cfg,int limit, int& step, int&flags,int bound){
    form Q[3];I q[3];makeQ(cfg,Q,q);
    twotang TT(cfg);
    auto test=[&](Point w)->int{
        if(normal(cfg.T[0],cfg.T[1],cfg.T[2],w)==Point{})return 0;
        for(int i=0;i<3;i++)if(TT.init(w,Q,q,i)){
            flags|=1<<i;
            for(int t=1;t<=bound;t++)for(int n=0;n<=t;n++)if(gcd(n,t)==1)
            for(int s:{1,-1})for(bool rev:{false,true}){
                if(rev&&(!n||t==n))continue;
                int num=s*(rev?t:n),den=rev?n:t;
                if(int r=TT.transverse(num,den)){
                    printf("cert %lld %d %d %d",(I)cfg.all,i,num,den);for(auto x:w)printf(" %lld",x);printf(" %d\n",r);
                    return r;
                }
            }
        }
        return 0;
    };
    step=0;
    for(auto w:cfg.S)if(int r=test(w))return r;
    Point w0=cfg.S[0],w1={};auto N=normal(cfg.T[0],cfg.T[1],cfg.T[2],w0);
    for(auto w:cfg.S)if(dot(N,w)){w1=w;break;}
    assert(w1!=Point{});
    for(step=1;step<=limit;step++){
        for(int j=1;j<=step;j++)if(gcd(j,step)==1){
            for(int s:{-1,1})for(bool rev:{false,true}){
                if(rev&&step==j)continue;
                auto w=(rev?j:step)*w0+(s*(rev?step:j))*w1;
                if(int r=test(w))return r;
            }
        }
    }
    return 0;
}
