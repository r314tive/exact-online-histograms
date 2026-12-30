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
map<array<int,4>,tally> summary;
void pattern(mask b,int size,int r,int k,int sing){
    if(r!=10)return;
    vector<split> a=products(b);
    int n=a.size();
    int best=min(1,n);
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(okpair(a[i],a[j])){
        best=max(best,2);
        for(int h=0;h<j;h++)if(ok3(a[i],a[j],a[h])){
            best=3;
            for(int d=0;d<h;d++)if(directly(b,a[i],a[j],a[h],a[d])){best=4;goto found;}
        }
    }
    found:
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
    add(0,sing);pattern(b,size,r,k,sing);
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
    printf("cpu %.3f\n",double(clock())/CLOCKS_PER_SEC);
}
