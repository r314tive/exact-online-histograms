#include <cmath>
#include <numeric>
#include <unordered_map>
// Orbit and incidence survey. Membership of points is represented by 35 bits.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <vector>
#include <ctime>
using namespace std;
using mask=uint64_t;
using ivec=array<int,5>;
constexpr mask bit(int i){return mask(1)<<(34-i);}
int indexof(mask a){return 34-__builtin_ctzll(a);}
int countbits(mask a){return __builtin_popcountll(a);}
ivec pts[35];
mask trans[120][35],tables[120][5][128];
vector<mask> span2[35],span3[35],hplanes;
long long visits[11],orbits[11],kept[11],tot[11],fail[11][4];
int row[10],stop=10;
vector<int> stats;
constexpr int prime=2147483647;
int mod(int64_t x){
    x=(x&prime)+(x>>31);
    x=(x&prime)+(x>>31);
    if(x>=prime)x-=prime;
    if(x<0)x+=prime;
    return int(x);
}
template<int width>
int rank_reduce(int a[][width],int n){
    int r=0;
    for(int j=0;r<n && j<width;j++){
        int p=r;
        while(p<n && !a[p][j])p++;
        if(p==n)continue;
        if(p!=r)swap(a[p],a[r]);
        int t=a[r][j];
        for(int i=r+1;i<n;i++)if(int x=a[i][j]){
            for(int k=j+1;k<width;k++)a[i][k]=mod(int64_t(t)*a[i][k]-int64_t(x)*a[r][k]);
            a[i][j]=0;
        }
        ++r;
    }
    return r;
}
int pt_rank(mask b){
    int a[5][5],n=0;
    while(b){
        int i=indexof(b);
        copy(pts[i].begin(),pts[i].end(),a[n++]);b-=bit(i);
    }
    return rank_reduce(a,n);
}
void spans(){
    set<mask> list[5];
    auto add=[&](mask b,int k){
        if(pt_rank(b)<k)return;
        mask u=b;
        for(int i=0;i<35;i++)if(!(u&bit(i))&&pt_rank(b|bit(i))==k)u|=bit(i);
        if(countbits(u)>=(k==4?5:2*k-1))list[k].insert(u);
    };
    for(int i=0;i<35;i++)for(int j=0;j<i;j++){
        add(bit(i)|bit(j),2);
        for(int k=0;k<j;k++){
            add(bit(i)|bit(j)|bit(k),3);
            for(int l=0;l<k;l++)add(bit(i)|bit(j)|bit(k)|bit(l),4);
        }
    }
    for(int i=0;i<35;i++){
        for(auto b:list[2])if(b&bit(i))span2[i].push_back(b);
        for(auto b:list[3])if(b&bit(i))span3[i].push_back(b);
    }
    hplanes.assign(list[4].begin(),list[4].end());
    printf("Incidences %zu %zu %zu\n",list[2].size(),list[3].size(),list[4].size());
}
void init(){
    map<ivec,int> order;
    int n=0;
    for(int i=0;i<5;i++)for(int j=i;j<5;j++)for(int k=j;k<5;k++){
       ivec p={};
       ++p[i];++p[j];++p[k];pts[n++]=p;
    }
    stable_sort(pts,pts+35,[](auto x,auto y){return count(x.begin(),x.end(),0)>count(y.begin(),y.end(),0);});
    for(int i=0;i<35;i++)order[pts[i]]=i;
    assert(order.size()==35);
    ivec z={0,1,2,3,4};int k=0;
    do{
        for(int i=0;i<35;i++){
            ivec p;
            for(int j=0;j<5;j++)p[j]=pts[i][z[j]];
            trans[k][i]=bit(order.at(p));
        }
        for(int i=0;i<5;i++)for(int j=1;j<128;j++)
            tables[k][i][j]=tables[k][i][j&(j-1)]|trans[k][34-7*i-__builtin_ctz(j)];
        ++k;
    }while(next_permutation(z.begin(),z.end()));
    assert(k==120);
    spans();
}
int orbit(mask b){
    int same=0;
    for(int i=0;i<120;i++){
        auto t=tables[i];
        mask c=t[0][b&127]|t[1][(b>>7)&127]|t[2][(b>>14)&127]|t[3][(b>>21)&127]|t[4][b>>28];
        if(c>b)return 0;
        same+=(c==b);
    }
    assert(same && 120%same==0);
    return 120/same;
}
struct tally{ long long reps=0,size=0;mask example=0; };
map<array<int,4>,tally> cases;

using vec=array<int,15>;
int inv(int t){
    assert(t);
    int h=1;
    for(int p=prime-2;p;p>>=1){
        if(p&1)h=mod(int64_t(h)*t);
        t=mod(int64_t(t)*t);
    }
    return h;
}
template<int width>
int kernel(int a[][width],int n,int u[][width]){
    int r=0,cp[width];
    bool used[width]={};
    for(int j=0;r<n && j<width;j++){
        int p=r;
        while(p<n && !a[p][j])p++;
        if(p==n)continue;
        if(p!=r)swap(a[p],a[r]);
        int t=inv(a[r][j]);
        for(int k=j;k<width;k++)a[r][k]=mod(int64_t(t)*a[r][k]);
        for(int i=0;i<n;i++)if(i!=r&&a[i][j]){
            int x=a[i][j];
            for(int k=j;k<width;k++)a[i][k]=mod(int64_t(a[i][k])-int64_t(x)*a[r][k]);
        }
        cp[r++]=j;used[j]=true;
    }
    int z=0;
    for(int j=0;j<width;j++)if(!used[j]){
        fill_n(u[z],width,0);
        u[z][j]=1;
        for(int i=0;i<r;i++)u[z][cp[i]]=mod(-a[i][j]);
        z++;
    }
    return z;
}
struct node{vec v; int idx;};
vector<node> testset[4];
vec evaluate(ivec x){
    vec v;
    int m=0;
    for(int j=0;j<5;j++)for(int k=j;k<5;k++)v[m++]=x[j]*x[k];
    return v;
}
void make_test(int denmax){
 for(int d=1;d<=denmax;d++){
    int t=8*d;
    for(int i=0;i<=t;i++)for(int j=0;j<=t-i;j++)
    for(int k=0;k<=t-i-j;k++)for(int l=0;l<=t-i-j-k;l++){
        ivec x={i-d,j-d,k-d,l-d,t-i-j-k-l-d};
        if(d>1&&i%d==0&&j%d==0&&k%d==0&&l%d==0)continue;
        int idx=-1;
        if(d==1)for(int z=0;z<35;z++)if(x==pts[z])idx=z;
        testset[d].push_back({evaluate(x),idx});
    }
 }
}
int jac(int forms[][15],int m,ivec x){
    int a[15][5]={};
    for(int i=0;i<m;i++){
        int z=0;
        for(int j=0;j<5;j++)for(int k=j;k<5;k++){
            a[i][j]=mod(a[i][j]+int64_t(x[k])*forms[i][z]);
            a[i][k]=mod(a[i][k]+int64_t(x[j])*forms[i][z]);z++;
        }
    }
    return rank_reduce(a,m);
}

int hit(mask b,int forms[][15],int m,int denmax){
    int q[15];uint32_t t=71;
    fill_n(q,15,0);
    for(int i=0;i<m;i++){
        t=t*314159265u+2719;
        for(int j=0;j<15;j++)q[j]=mod(q[j]+int64_t(t%prime)*forms[i][j]);
    }
    for(int d=1;d<=denmax;d++)for(auto&item:testset[d]){
        auto&v=item.v;
        int64_t w=0;
        for(int j=0;j<15;j++)w+=int64_t(q[j])*v[j];
        if(mod(w))continue;
        if(item.idx>=0&&(b&bit(item.idx)))continue;
        bool flag=true;
        for(int i=0;flag&&i<m;i++){
            int64_t w=0;
            for(int j=0;j<15;j++)w+=int64_t(forms[i][j])*v[j];
            if(mod(w))flag=false;
        }
        if(flag)return d;
    }
    return 0;
}
int checkDen=1;
map<array<int,4>,tally> detailed;

using ll=long long;
int dot5(ivec a,ivec b){
    int u=0;
    for(int i=0;i<5;i++)u+=a[i]*b[i];
    return u;
}
int det3(ivec a,ivec b,ivec c,int i,int j,int k){
    return a[i]*(b[j]*c[k]-b[k]*c[j])+a[j]*(b[k]*c[i]-b[i]*c[k])+a[k]*(b[i]*c[j]-b[j]*c[i]);
}
int det4(ivec a,ivec b,ivec c,ivec d,int i,int j,int k,int l){
    return a[i]*det3(b,c,d,j,k,l)-a[j]*det3(b,c,d,i,k,l)+a[k]*det3(b,c,d,i,j,l)-a[l]*det3(b,c,d,i,j,k);
}
ivec normal(ivec a,ivec b,ivec c,ivec d){
    ivec t;
    for(int i=0;i<5;i++)t[i]=det4(a,b,c,d,(i+1)%5,(i+2)%5,(i+3)%5,(i+4)%5);
    int g=0;
    for(int z:t)g=gcd(g,z);
    if(g){
        for(int z:t)if(z){if(z<0)g=-g;break;}
        for(int& z:t)z/=g;
    }
    return t;
}
struct plane{
    ivec h;
    mask covered;
};
using split=array<plane,2>;
map<mask,plane> pre;
unordered_map<mask,plane> bymask;
plane genplane(mask b){
    assert(countbits(b)==4);
    ivec p[4];
    for(int i=0;i<4;i++){p[i]=pts[indexof(b)];b&=b-1;}
    auto h=normal(p[0],p[1],p[2],p[3]);
    mask w=0;
    if(h!=ivec{})for(int i=0;i<35;i++)if(!dot5(h,pts[i]))w|=bit(i);
    return {h,w};
}
void allplanes(){
    for(int i=0;i<35;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++)for(int l=0;l<k;l++){
        mask b=bit(i)|bit(j)|bit(k)|bit(l);
        plane z=genplane(b);
        bymask.emplace(b,z);
        if(z.covered&&countbits(z.covered)>=5)pre.emplace(z.covered,z);
    }
    assert(pre.size()==hplanes.size());
    printf("Generated %zu, %zu normals\n",bymask.size(),pre.size());
}
vector<split> products(mask b){
    vector<split> out;
    auto add=[&](plane p,plane q){
        if(!q.covered||((p.covered|q.covered)&b)!=b)return;
        if(p.covered>q.covered)swap(p,q);
        for(auto& u:out)if(u[0].covered==p.covered&&u[1].covered==q.covered)return;
        out.push_back({p,q});
    };
    for(auto h:hplanes)if(countbits(b&h)>=5){
        auto p=pre.at(h);
        auto u=b&~h;
        if(countbits(u)==5){
            for(mask t=u;t;t&=t-1){
                auto q=bymask.at(u^(t&-t));
                if(q.covered){add(p,q);break;}
            }
        }else{
            if(countbits(u)==4){
                auto q=bymask.at(u);
                if(q.covered){add(p,q);continue;}
                u&=u-1;
            }
            assert(countbits(u)==3);
            for(auto t=b&h;t;t&=t-1)add(p,bymask.at(u|(t&-t)));
        }
    }
    return out;
}
bool oktriple(plane a,plane b,plane c){
    auto x=a.covered,y=b.covered,z=c.covered;
    if(x==y||y==z||x==z)return false;
    if((x&y&~z)||(x&z&~y)||(y&z&~x))return true;

    for(int i=0;i<5;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++)if(det3(a.h,b.h,c.h,i,j,k))return true;
    return false;
}
bool ok3(const split& a,const split& b,const split& c){
    for(auto& h:a)for(auto& i:b)for(auto& j:c)if(!oktriple(h,i,j))return false;
    return true;
}
bool okpair(const split&a,const split&b){
    for(auto& h:a)for(auto& i:b)if(h.covered==i.covered)return false;
    return true;
}
bool directly(mask b,const split& a,const split& B,const split& c,const split& d){
    for(auto& h:a)for(auto& i:B)for(auto& j:c)for(auto& k:d){
        auto v=normal(h.h,i.h,j.h,k.h);
        if(v==ivec{})return false;
        if((b&h.covered&i.covered&j.covered&k.covered))continue;
        int s=accumulate(v.begin(),v.end(),0);
        if(!s)continue;
        bool inside=true;
        for(int t:v)if((s+3*t)*(s<0?-1:1)<0)inside=false;
        if(inside)return false;
    }
    return true;
}

using prec=long double;
using fvec=array<prec,15>;
using fthree=array<prec,3>;
struct line{
    int known;
    fthree a,b;
};
struct frame{
    int free_idx[5];fvec forms[5];
    void make(int a[][15],int forms0[][15]){
        bool pivot[15]={};
        for(int i=0;i<10;i++){
            int u=0;
            while(!a[i][u])u++;
            pivot[u]=true;
        }
        int j=0;
        for(int i=0;i<15;i++)if(!pivot[i])free_idx[j++]=i;
        assert(j==5);
        for(int i=0;i<5;i++){
            for(int j=0;j<15;j++){
                int x=forms0[i][j],p=prime,r=1,t=0;
                while(x>32767){
                    int q=p/x,v=p%x;p=x;x=v;
                    int u=t-q*r;t=r;r=u;
                }
                assert(r && abs(r)<=32767);
                forms[i][j]=prec(x)/r;
            }
        }
        for(int i=0;i<5;i++)for(int j=0;j<10;j++){
            auto v=evaluate(pts[row[j]]);
            prec w=0;
            for(int k=0;k<15;k++)w+=forms[i][k]*v[k];
            assert(abs(w)<1e-10);
        }
    }
    void complement(const split& a,const split& b,const split& c,int &u,int& v)const {
        int f[3][5]={};
        auto read=[&](int i,const split&s){
            auto &x=s[0].h,&y=s[1].h;
            int k=0,m=0;
            for(int j=0;j<5;j++)for(int h=j;h<5;h++){
                if(m<5&&k==free_idx[m]){
                    f[i][m++]=x[j]*y[h]+(j==h?0:x[h]*y[j]);
                }
                ++k;
            }
            assert(m==5);
        };
        read(0,a);read(1,b);read(2,c);
        int k=0;u=v=-1;
        for(int j=0;j<5;j++){
            int h=k;
            while(h<3&&!f[h][j])h++;
            if(h==3){if(u<0)u=j;else v=j;continue;}
            if(h!=k)swap(f[h],f[k]);
            for(int i=k+1;i<3;i++){
                for(int l=j+1;l<5;l++)f[i][l]=mod(ll(f[k][j])*f[i][l]-ll(f[i][j])*f[k][l]);
            }
            ++k;
        }
        assert(k==3&&u>=0&&v>=0);
    }
};
prec bilinear(const fvec&f,ivec a,ivec b){
    int k=0;prec w=0;
    for(int i=0;i<5;i++)for(int j=i;j<5;j++)w+=f[k++]*(ll(a[i])*b[j]+ll(a[j])*b[i]);
    return w;
}
bool test_line(mask b,const plane&h,const plane&i,const plane&j,const fvec& f,const fvec&g,line &o){
    auto marks=b&h.covered&i.covered&j.covered;
    int m=countbits(marks);
    assert(m<=2);
    o.known=m;
    ivec u={},v={};
    if(m==2){
        u=pts[indexof(marks)];v=pts[indexof(marks&(marks-1))];
        o.a={bilinear(f,u,v),0,0};o.b={bilinear(g,u,v),0,0};return true;
    }
    for(int h0=0;h0<5;h0++){
        ivec q={1,1,1,1,1};q[h0]+=3;
        auto w=normal(h.h,i.h,j.h,q);
        int s=accumulate(w.begin(),w.end(),0);
        if(!s)continue;
        if(s<0){for(int& t:w)t=-t;s=-s;}
        bool good=true;
        for(int t:w)if(3*t+s<0)good=false;
        if(!good)continue;
        if(u==ivec{})u=w;
        else if(u!=w){v=w;break;}
    }
    if(v==ivec{}){
        assert(!m);
        if(u==ivec{})return false;
        v=u;
    }
    if(m==1){
        auto w=pts[indexof(marks)];
        o.a={bilinear(f,u,u),bilinear(f,v,v),bilinear(f,w,u)};
        o.b={bilinear(g,u,u),bilinear(g,v,v),bilinear(g,w,u)};
    }else{
        o.a={bilinear(f,u,u),bilinear(f,v,v),bilinear(f,u,v)};
        o.b={bilinear(g,u,u),bilinear(g,v,v),bilinear(g,u,v)};
    }
    return true;
}

bool okquad(line&L,prec x,prec y){
    auto t=[&](int i){return L.a[i]*x+L.b[i]*y;};
    auto a=t(0);
    if(L.known==2)return abs(a)>1e-10;
    auto b=t(1);
    if(abs(a)<1e-10||abs(b)<1e-10)return false;
    if(L.known){
        if(a*b>0)return abs(t(2))<1e-10;
        return true;
    }
    if(a*b<0)return false;
    auto c=t(2);
    return a*c>=0||a*b-c*c>1e-10;
}
bool pencil(mask b,const split& A,const split&B,const split& C,const frame& F){
    int u,v;F.complement(A,B,C,u,v);
    auto&f=F.forms[u];auto&g=F.forms[v];
    line ls[8];
    int n=0;
    for(auto&h:A)for(auto&i:B)for(auto&j:C)if(test_line(b,h,i,j,f,g,ls[n]))n++;
    auto check=[&](prec x,prec y){
        for(int i=0;i<n;i++)if(!okquad(ls[i],x,y))return false;
        return true;
    };
    if(check(1,0)||check(0,1)||check(1,1)||check(1,-1))return true;
    for(int i=0;i<n;i++){
        auto L=ls[i];
        if(L.known==1&&check(L.b[2],-L.a[2]))return true;
        if(L.known==2)continue;
        for(int k=0;k<2;k++){
            prec x=L.b[k],y=-L.a[k];
            if(check(x-1e-5L*y,y+1e-5L*x)||check(x+1e-5L*y,y-1e-5L*x))return true;
        }
        if(!L.known){
            prec a=L.a[0]*L.a[1]-L.a[2]*L.a[2],c=L.b[0]*L.b[1]-L.b[2]*L.b[2];
            prec b=(L.a[0]*L.b[1]+L.a[1]*L.b[0])/2-L.a[2]*L.b[2];
            prec delta=b*b-a*c;
            if(delta>=0){
                for(auto x:{-b+sqrtl(delta),-b-sqrtl(delta)}){
                    prec y=a;
                    if(check(x-1e-5L*y,y+1e-5L*x)||check(x+1e-5L*y,y-1e-5L*x))return true;
                }
            }
        }
    }
    return false;
}
map<array<int,4>,tally> summary;

map<array<int,4>,tally> pairpat;
void inspect(mask b,int size,int k,int sing,const vector<split>&a,int best){
    int n=a.size();
    int good=0;
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(okpair(a[i],a[j])){
        int ct[5]={};
        for(auto&h:a[i])for(auto&w:a[j])++ct[countbits(b&h.covered&w.covered)];
        int code=0;
        for(int p:ct)code=code*10+p;
        good=min(good?good:99999,code);
    }
    auto& t=pairpat[{k,sing,best,good}];
    t.reps++;t.size+=size;t.example=b;
}

void pattern(mask b,int size,int r,int k,int sing,int al[][15],int f0[][15]){
    if(r!=10)return;
    frame F; F.make(al,f0);
    vector<split> a=products(b);
    int n=a.size();
    int best=min(1,n);
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(okpair(a[i],a[j])){
        best=max(best,2);
        for(int h=0;h<j;h++)if(ok3(a[i],a[j],a[h])){
            best=3;
            if(pencil(b,a[i],a[j],a[h],F)){best=5;goto found;}
            for(int d=0;d<h;d++)if(directly(b,a[i],a[j],a[h],a[d])){best=4;goto found;}
        }
    }
    found:
    if(best<4)inspect(b,size,k,sing,a,best);
    auto& t=summary[{k,sing,best/2,best}];
    t.reps++;t.size+=size;t.example=b;
}
void record(mask b,int size,int a[][15],int r,int k){
    auto add=[&](int h,int j){
        auto&t=detailed[{r,k,h,j}];
        t.reps++;t.size+=size;t.example=b;
    };
    if(k>=8&&r==10){add(-1,-1);return;}
    if(k>=9&&r==9){add(-1,-1);return;}
    int forms[15][15];
    int n=kernel(a,10,forms);
    assert(n==15-r);
    int bad=hit(b,forms,n,checkDen);
    if(bad){add(bad,-1);return;}
    int sing=0;
    for(int j=0;j<10;j++)sing+=jac(forms,n,pts[row[j]])<4;
    add(0,sing);pattern(b,size,r,k,sing,a,forms);
}

void visit(mask b,int size){
    int a[10][15]={};
    for(int i=0;i<10;i++){
        int m=0;
        for(int j=0;j<5;j++)for(int k=j;k<5;k++)a[i][m++]=pts[row[i]][j]*pts[row[i]][k];
    }
    int c[10][15];for(int i=0;i<10;i++)copy_n(a[i],15,c[i]);
    int r=rank_reduce(c,10),k=6;
    for(auto h:hplanes)k=max(k,countbits(h&b));
    record(b,size,a,r,k);
    int v=countbits(b>>30),w=countbits(b&1023);
    auto& t=cases[{r,k,v,w}];
    t.reps++;t.size+=size;t.example=b;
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
int main(int argc,char**argv){
    if(argc>1)stop=atoi(argv[1]);
    assert(stop>=1 && stop<=10);
    if(argc>2)checkDen=atoi(argv[2]);assert(checkDen>=1 && checkDen<=3);
    init(); allplanes(); make_test(checkDen); dfs(0,0,0);
    for(int k=1;k<=stop;k++)printf("k %d visited %lld canonical %lld excluded %lld %lld kept %lld total %lld\n",k,visits[k],orbits[k],fail[k][2],fail[k][3],kept[k],tot[k]);
    map<pair<int,int>,tally> grouped;
    for(auto&it:cases){
        auto [r,k,v,w]=it.first;
        auto& t=it.second;
        printf("case %d %d %d %d reps %lld total %lld example %llu\n",r,k,v,w,t.reps,t.size,(unsigned long long)t.example);
        auto& g=grouped[{r,k}];g.reps+=t.reps;g.size+=t.size;
    }
    for(auto&it:grouped)printf("group %d %d %lld %lld\n",it.first.first,it.first.second,it.second.reps,it.second.size);
    for(auto&it:detailed){
        auto [r,k,h,j]=it.first;
        auto& t=it.second;
        printf("bin %d %d %d %d %lld %lld %llu\n",r,k,h,j,t.reps,t.size,(unsigned long long)t.example);
    }
    for(auto&it:summary){
        auto [k,s,j,h]=it.first;
        auto& t=it.second;
        printf("summary %d %d %d %lld %lld %llu\n",k,s,h,t.reps,t.size,(unsigned long long)t.example);
    }
    for(auto&it:pairpat){
        auto [k,s,j,h]=it.first;
        auto& t=it.second;
        printf("pair %d %d %d %05d %lld %lld %llu\n",k,s,j,h,t.reps,t.size,(unsigned long long)t.example);
    }
    printf("cpu %.3f\n",double(clock())/CLOCKS_PER_SEC);
}
