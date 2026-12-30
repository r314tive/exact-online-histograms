#include "base.hpp"
using mat=array<I,4>;
mat mul(mat a,mat b){return {a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]};}
II isqrt(II n){
    if(n<=0)return 0;
    II m=II(sqrt((long double)n));
    while(m>n/m)m--;
    while(m+1<=n/(m+1))m++;
    return m;
}
struct rational{I n,d;};
rational rat(I n,I d){I g=gcd(n,d);return g?rational{n/g,d/g}:rational{0,0};}
constexpr I sc=1<<20;
struct range{
    II lo,hi;
};
range bounds(II lo,II hi,II d){
    assert(d);
    if(d<0)return bounds(-hi,-lo,-d);
    return {lo/d-1,hi/d+1};
}
bool inside(const config&cfg,Point w,range x[3]){
    bool pos=false,neg=false;
    for(int j=0;j<5;j++){
        I w0=accumulate(w.begin(),w.end(),0LL)+3*w[j];
        II lo=II(w0)*sc,hi=lo;
        for(int i=0;i<3;i++){
            int t=3+3*cfg.T[i][j];lo+=t*x[i].lo;hi+=t*x[i].hi;
        }
        if(lo>0)pos=true;
        if(hi<0)neg=true;
        if(pos&&neg)return false;
    }
    return true;
}
bool inside(const config&cfg,Point w,rational x[3]){
    range t[3];
    for(int i=0;i<3;i++)t[i]=bounds(II(x[i].n)*sc,II(x[i].n)*sc,x[i].d);
    return inside(cfg,w,t);
}
int try_tangent(config&cfg,Point w,form Q[3],I q[3]){
    if(normal(cfg.T[0],cfg.T[1],cfg.T[2],w)==Point{})return -1;
    mat M[3],A[3];
    int degen=-1;
    for(int i=0;i<3;i++){
        int j=(i+1)%3,k=(i+2)%3;
        I a=q[i]*cfg.h[i],b=pol(Q[i],w,cfg.h[i]*cfg.T[j]-cfg.h[j]*cfg.T[i]),c=pol(Q[i],w,cfg.h[i]*cfg.T[k]-cfg.h[k]*cfg.T[i]),d=pol(Q[i],w,w)/2*cfg.h[i];
        M[i]=primitive(mat{-b,-d,a,c});
        for(auto v:M[i])if(abs(v)>500000)return -2;
        if(M[i][0]*M[i][3]==M[i][1]*M[i][2])degen=i;
    }
    if(degen>=0){
        int i=degen,j=(i+1)%3,k=(i+2)%3;
        for(bool left:{false,true}){
            rational x[3];
            int t=left?j:k;
            x[t]=left?rat(-M[i][3],M[i][2]):rat(M[i][0],M[i][2]);
            bool impossible=false;
            for(int step=0;step<2;step++){
                int next=left?(t+2)%3:(t+1)%3;
                auto m=M[3-t-next];
                auto [n,d]=x[t];
                x[next]=left?rat(m[3]*n-m[1]*d,-m[2]*n+m[0]*d):rat(m[0]*n+m[1]*d,m[2]*n+m[3]*d);
                if(!x[next].d){
                    if(!x[next].n)return -3;
                    impossible=true;break;
                }
                t=next;
            }
            if(!impossible&&inside(cfg,w,x))return -4;
        }
        return 2;
    }
    int flat=-1;
    for(int i=0;i<3;i++){
        A[i]=mul(M[(i+1)%3],mul(M[i],M[(i+2)%3]));
        if(!A[i][2]){
            if(A[i][0]==A[i][3])return A[i][1]?3:-5;
            flat=i;
        }
    }
    if(flat>=0){
        I L=A[flat][3];
        rational x[3];
        for(int i=0;i<3;i++){
            if(!A[i][2]){
                if(A[i][3]!=L)return 4;
                x[i]=rat(-A[i][1],A[i][0]-L);
            }else x[i]=rat(L-A[i][3],A[i][2]);
        }
        return inside(cfg,w,x)?-6:5;
    }
    II tr=A[0][0]+A[0][3],delta=tr*tr-4*(II(A[0][0])*A[0][3]-II(A[0][1])*A[0][2]);
    if(delta<0)return 1;
    if(delta>=(II(1)<<85))return -7;
    II u=isqrt(delta*sc*sc);
    for(int sign:{-1,1}){
        range t[3];
        for(int i=0;i<3;i++){
            auto a=A[i];
            II p=II(a[0]-a[3])*sc+u*sign;
            t[i]=bounds(p-1,p+1,2*II(a[2]));
        }
        if(inside(cfg,w,t))return -8;
    }
    return 6;
}
void makeQ(config&cfg,form Q[3],I q[3]){
    assert(cfg.rank==3);
    triple C[3];
    for(int j=0;j<3;j++)for(int i=0;i<3;i++)C[i][j]=cfg.A[j][i];
    for(int i=0;i<3;i++){
        auto v=primitive(cross(C[(i+1)%3],C[(i+2)%3]));
        for(int k=0;k<15;k++)Q[i][k]=cfg.F[0][k]*v[0]+cfg.F[1][k]*v[1]+cfg.F[2][k]*v[2];
        Q[i]=primitive(Q[i]);
        q[i]=pol(Q[i],cfg.T[(i+1)%3],cfg.T[(i+2)%3]);assert(q[i]);
    }
}
int search(config&cfg,int limit, int& step, int&flags){
    form Q[3];I q[3];makeQ(cfg,Q,q);
    auto test=[&](Point w)->int{
        auto r=try_tangent(cfg,w,Q,q);
        if(r<0)flags|=1<<(-r);
        return max(0,r);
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
