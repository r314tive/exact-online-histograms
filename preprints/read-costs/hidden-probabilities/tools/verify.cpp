// Verify uncompressed partial rows, all concrete contexts and every destination.
// The calculation uses no external graph index or precomputed residual tables.
#include <array>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <zlib.h>
#include <sys/resource.h>
using namespace std;
using Z = __uint128_t;
using Hist = array<int,5>;
struct Bad { int line; };
#define require(ok) do { if (!(ok)) throw Bad{__LINE__}; } while (0)
struct Reader {
    gzFile input;
    array<unsigned char,65536> buf;
    size_t i=0, len=0;
    bool ended=false;
    Reader(const char *file) : input(gzopen(file,"rb")) { require(input); }
    int get() {
        if (i==len) {
            int n=gzread(input,buf.data(),buf.size());
            require(n>=0);
            i=0; len=n;
            if (!len) return -1;
        }
        return buf[i++];
    }
    Z number() {
        require(!ended);
        int c=get();
        require(c>='0'&&c<='9');
        Z x=0;
        do {
            x=10*x+(c-'0');
            require(x < (Z(1)<<107));
            c=get();
        } while(c>='0'&&c<='9');
        require(c==32 || c==10);
        ended=(c==10);
        return x;
    }
    int idx(size_t n) { Z x=number(); require(x<n); return int(x); }
    void end() { require(ended); ended=false; }
    void close() { require(get()==-1); require(gzclose(input)==Z_OK); }
};
struct Bag {
    vector<int> key;
    vector<Z> weight;
    Z sum=0;
    void read(Reader &r, size_t count, Z limit) {
        size_t n=r.idx(count+1);
        key.resize(n);
        weight.resize(n);
        for(size_t j=0;j<n;++j){
            key[j]=r.idx(count);
            require(!j || key[j-1]<key[j]);
            weight[j]=r.number();
            require(weight[j]>0 && weight[j]<=limit);
            sum+=weight[j];
        }
    }
    template<class F> void each(F f) const {
        for(size_t j=0;j<key.size();++j) f(key[j],weight[j]);
    }
};
struct Source {
    Z b;
    int level;
    array<Bag,6> ans,next;
};
struct Context {
    int level;
    bool rep;
    Hist n,child;
    Bag copies,grant;
    Z full;
};
vector<Hist> draws;
int choose[16][6];
void prepare(){
    choose[0][0]=1;
    for(int n=1;n<16;++n){
        choose[n][0]=1;
        for(int k=1;k<=5;++k) choose[n][k]=choose[n-1][k-1]+choose[n-1][k];
    }
    for(int a=5;a>=0;--a)for(int b=5-a;b>=0;--b)
        for(int c=5-a-b;c>=0;--c)for(int d=5-a-b-c;d>=0;--d)
            draws.push_back({a,b,c,d,5-a-b-c-d});
    require(draws.size()==126);
}
#include "permcheck.inc"
void run(const char *file, int depth=10) {
    require(depth>=1 && depth<=10);
    Reader r(file);
    Z U=r.number();
    require(U>0);
    vector<Source> ps(r.idx(300000));
    vector<Context> xs(r.idx(110000));
    r.end();
    require(!xs.empty());
    size_t nrep=0,nedges=0,totalP=0,totalX=0;
    for(size_t j=0;j<ps.size();++j){
        auto &p=ps[j];
        p.level=r.idx(10); p.b=r.number();
        require(p.b>0 && p.b<=U);
        require(!j || ps[j-1].level<=p.level);
        totalP+=p.level<depth;
        for(int a=0;a<6;++a){
            p.ans[a].read(r,126,p.b);
            p.next[a].read(r,ps.size(),p.b);
            require(p.ans[a].sum==p.next[a].sum);
            if(a)require(p.ans[0].sum+p.ans[a].sum==p.b);
        }
        r.end();
    }
    for(size_t j=0;j<ps.size();++j){
        auto &p=ps[j];
        for(auto &t:p.next)t.each([&](int k,Z){require(p.level==9 ? j==size_t(k) : ps[k].level==p.level+1);});
    }
    vector<bool> seen(xs.size(),false);
    seen[0]=true;
    for(size_t i=0;i<xs.size();++i){
        auto &x=xs[i];
        x.level=r.idx(10);x.rep=r.idx(2);
        if(x.level<depth) {++totalX; nrep+=x.rep;}
        require(!i || xs[i-1].level<=x.level);
        int t=0;
        for(int &z:x.n)t+=z=r.idx(15);
        require(t==x.level+5);
        for(int &y:x.child)y=r.idx(xs.size());
        x.copies.read(r,ps.size(),512);
        x.grant.read(r,ps.size(),U);
        require(x.copies.sum <= 512 && x.grant.sum<=U);
        Z used=0;
        x.copies.each([&](int p,Z m){require(ps[p].level==x.level);used+=m*ps[p].b;});
        require(used<U);
        x.full=U-used;
        if(!i)require(x.level==0 && !used && x.rep);
        r.end();
    }
    r.close();
    vector<Z> budget(ps.size(),0);
    for(size_t j=0;j<xs.size();++j){
        auto &x=xs[j];
        if(x.level>=depth)break;
        require(seen[j]);
        Z out[6][126]{};
        x.copies.each([&](int p,Z m){
            for(int a=0;a<6;++a)
                ps[p].ans[a].each([&](int y,Z v){out[a][y]+=m*v;});
        });
        Z den=choose[6+x.level][5], remain=0;
        require(U%den==0);
        for(int y=0;y<126;++y){
            Z want[5], common=U;
            for(int a=0;a<5;++a){
                Z z=U/den;
                for(int i=0;i<5;++i)z*=choose[x.n[i]+(a==i)][draws[y][i]];
                want[a]=z;
                common=min(common,z);
            }
            require(out[0][y]<=common);
            remain+=common-out[0][y];
            for(int a=0;a<5;++a)require(common+out[a+1][y]<=want[a]);
        }
        require(remain<=x.full);
        if(x.level+1==depth)continue;
        require(x.grant.sum==remain);
        for(int a=0;a<5;++a){
            int id=x.child[a];
            auto &q=xs[id];
            seen[id]=true;++nedges;
            require(q.level==x.level+1);
            for(int i=0;i<5;++i)require(q.n[i]==x.n[i]+(i==a));
            q.copies.each([&](int i,Z m){ budget[i]=m*ps[i].b; });
            auto charge=[&](int i,Z v){require(v<=budget[i]);budget[i]-=v;};
            x.grant.each(charge);
            x.copies.each([&](int p,Z m){
                for(int action:{0,a+1})
                    ps[p].next[action].each([&](int i,Z v){charge(i,m*v);});
            });
            Z left=q.full;
            q.copies.each([&](int i,Z){left+=budget[i];budget[i]=0;});
            require(left+remain==x.full);
        }
    }
    checkFrames(file,ps,xs);
    struct rusage ru;
    getrusage(RUSAGE_SELF,&ru);
    printf("PASS %s at depth %d P=%zu X=%zu reps=%zu edges=%zu peakRSS=%ld\n",file,depth,totalP,totalX,nrep,nedges,ru.ru_maxrss);
    fflush(stdout);
}
int main(int argc,char **argv){
    if(argc<2)return 3;
    prepare();
    int depth=10, j=1;
    if(argc>3 && argv[1][0]=='-'){depth=atoi(argv[2]);j=3;}
    for(;j<argc;++j){
        try {run(argv[j],depth);}
        catch(Bad e) {fprintf(stderr,"FAIL %s check %d\n",argv[j],e.line);return 1;}
    }
}

