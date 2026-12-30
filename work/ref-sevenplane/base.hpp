#define main baseline_main
#define visit baseline_visit
#define dfs baseline_dfs
#include "../denominators/quadratic/survey3.cpp"
#undef dfs
#undef visit
#undef main
#include <numeric>
#include <cmath>
#include <limits>
#include <string>
using namespace std;
void test(mask b,int size,int a[][15],int forms[][15],vector<mask>&hs,int sing);
int noncandidates=0, candidates=0;
void visit(mask b,int size){
    vector<mask> hs;
    for(auto h:hplanes)if(countbits(b&h)>=7){
        if(countbits(b&h)>7)return;
        hs.push_back(b&h);
    }
    if(!hs.size())return;
    int a[10][15]={},forms[15][15];
    for(int i=0;i<10;i++){
        auto v=evaluate(pts[row[i]]);
        copy(v.begin(),v.end(),a[i]);
    }
    int n=kernel(a,10,forms);
    assert(n==5);
    int bad=hit(b,forms,n,checkDen);
    if(bad){++noncandidates;return;}
    ++candidates;
    int sing=0;
    for(int j=0;j<10;j++)sing+=jac(forms,n,pts[row[j]])<4;
    test(b,size,a,forms,hs,sing);
}
void dfs(mask prefix,int n,int pos){
    for(int i=pos;i<=35-(stop-n);i++){
        auto s=prefix|bit(i);
        int k=n+1;
        visits[k]++;
        int size=orbit(s);
        if(!size)continue;
        orbits[k]++;
        bool ok=true;
        for(auto t:span2[i])if(countbits(s&t)>=3){ok=false;fail[k][2]++;break;}
        if(!ok)continue;
        for(auto t:span3[i])if(countbits(s&t)>=5){ok=false;fail[k][3]++;break;}
        if(!ok)continue;
        ++kept[k];tot[k]+=size;row[n]=i;
        if(k<stop)dfs(s,k,i+1);
        else if(k==10)visit(s,size);
    }
}
using I=long long;
using II=__int128;
using Point=array<I,5>;
Point get(int i){Point x;for(int j=0;j<5;j++)x[j]=pts[i][j];return x;}
Point pop(mask&b){auto p=get(indexof(b));b&=b-1;return p;}
Point operator*(I s,Point a){for(auto& x:a)x*=s;return a;}
Point operator+(Point a,Point b){for(int i=0;i<5;i++)a[i]+=b[i];return a;}
Point operator-(Point a,Point b){for(int i=0;i<5;i++)a[i]-=b[i];return a;}
I dot(Point a,Point b){I r=0;for(int i=0;i<5;i++)r+=a[i]*b[i];return r;}
I det3(Point a,Point b,Point c,int i,int j,int k){
    return a[i]*(b[j]*c[k]-b[k]*c[j])+a[j]*(b[k]*c[i]-b[i]*c[k])+a[k]*(b[i]*c[j]-b[j]*c[i]);
}
I det4(Point a,Point b,Point c,Point d,int i,int j,int k,int l){
    return a[i]*det3(b,c,d,j,k,l)-a[j]*det3(b,c,d,i,k,l)+a[k]*det3(b,c,d,i,j,l)-a[l]*det3(b,c,d,i,j,k);
}
template<size_t N> array<I,N> primitive(array<I,N> x){
    I g=0;for(auto u:x)g=gcd(g,u);if(!g)return x;
    for(auto u:x)if(u){if(u<0)g=-g;break;}
    for(auto&u:x)u/=g;
    return x;
}
Point normal(Point a,Point b,Point c,Point d){
    Point t;
    for(int i=0;i<5;i++)t[i]=det4(a,b,c,d,(i+1)%5,(i+2)%5,(i+3)%5,(i+4)%5);
    return primitive(t);
}
using form=array<I,15>;
I pol(const form&f,Point a,Point b){
    int z=0;I r=0;
    for(int i=0;i<5;i++)for(int j=i;j<5;j++)r+=f[z++]*(a[i]*b[j]+a[j]*b[i]);
    return r;
}
form lift(int f[15]){
    I den=1,nums[15],dens[15];
    for(int j=0;j<15;j++){
        I x=f[j],p=prime,r=1,t=0;
        while(x>32767){I q=p/x,v=p%x;p=x;x=v; I u=t-q*r;t=r;r=u;}
        assert(r&&abs(r)<=32767);
        nums[j]=x; dens[j]=r; den=lcm(den,r);
    }
    form c;
    for(int j=0;j<15;j++)c[j]=nums[j]*(den/dens[j]);
    c=primitive(c);
    for(int j:row)assert(pol(c,get(j),get(j))==0);
    return c;
}
using triple=array<I,3>;
triple cross(triple a,triple b){
   return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};
}
I dot3(triple x,triple y){return x[0]*y[0]+x[1]*y[1]+x[2]*y[2];}
struct config {
    Point S[7],T[3],H;
    I h[3];form F[5];
    triple A[5];
    int rank,inP;
    mask ms,all;
    config(mask b,mask s,form*f):ms(s),all(b){
        auto t=b^s;
        for(auto&x:T)x=pop(t);
        for(auto&x:S)x=pop(s);
        for(int i=3;i<7;i++){
            H=normal(S[0],S[1],S[2],S[i]);
            if(H!=Point{})break;
        }
        assert(H!=Point{});
        inP=0;
        for(auto x:S){assert(dot(x,H)==0);inP+=normal(T[0],T[1],T[2],x)==Point{};}
        for(int i=0;i<3;i++){h[i]=dot(T[i],H);assert(h[i]);}
        rank=0;
        for(int k=0;k<5;k++){
            F[k]=f[k];
            for(int i=0;i<3;i++)A[k][i]=pol(F[k],T[(i+1)%3],T[(i+2)%3]);
            if(A[k]==triple{})continue;
            if(rank==1&&cross(A[0],A[k])==triple{})continue;
            if(rank==2&&!dot3(A[k],cross(A[0],A[1])))continue;
            if(rank==3)continue;
            swap(F[rank],F[k]);swap(A[rank],A[k]);++rank;
        }
    }
};
