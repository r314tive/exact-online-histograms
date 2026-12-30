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
        if(countbits(u)>=2*k-1)list[k].insert(u);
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
void visit(mask b,int size){
    int a[10][15]={};
    for(int i=0;i<10;i++){
        int m=0;
        for(int j=0;j<5;j++)for(int k=j;k<5;k++)a[i][m++]=pts[row[i]][j]*pts[row[i]][k];
    }
    int r=rank_reduce(a,10),k=6;
    for(auto h:hplanes)k=max(k,countbits(h&b));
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
    init();dfs(0,0,0);
    for(int k=1;k<=stop;k++)printf("k %d visited %lld canonical %lld excluded %lld %lld kept %lld total %lld\n",k,visits[k],orbits[k],fail[k][2],fail[k][3],kept[k],tot[k]);
    map<pair<int,int>,tally> grouped;
    for(auto&it:cases){
        auto [r,k,v,w]=it.first;
        auto& t=it.second;
        printf("case %d %d %d %d reps %lld total %lld example %llu\n",r,k,v,w,t.reps,t.size,(unsigned long long)t.example);
        auto& g=grouped[{r,k}];g.reps+=t.reps;g.size+=t.size;
    }
    for(auto&it:grouped)printf("group %d %d %lld %lld\n",it.first.first,it.first.second,it.second.reps,it.second.size);
    printf("cpu %.3f\n",double(clock())/CLOCKS_PER_SEC);
}
