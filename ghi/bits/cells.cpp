// Integer ranks for the finite weighted-sum rows in a histogram certificate.
// Exact arithmetic. Uses GMP on LP64, only on the local, pinned input set.
// There are no file operations. See cells.py for framing and model checks.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <exception>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Z = mpz_class;
using N = unsigned long;
using W = unsigned __int128;
using std::vector;
static_assert(sizeof(N) == 8);
static void need(bool cond, const char* text) {
    if (!cond) throw std::runtime_error(text);
}
static N bits(const Z& n) {
    need(n > 0, "empty alphabet");
    return n == 1 ? 0 : mpz_sizeinbase(n.get_mpz_t(),2)-(mpz_popcount(n.get_mpz_t())==1);
}
static Z wide(W v) {
    N hi=v>>64;
    if (!hi) return Z(N(v));
    return (Z(hi)<<64)+N(v);
}
static W narrow(const Z &n) {
    need(n>=0 && mpz_sizeinbase(n.get_mpz_t(),2)<=128, "wide index");
    N lo=n.get_ui();
    if (mpz_fits_ulong_p(n.get_mpz_t())) return lo;
    Z hi=n>>64;
    return W(hi.get_ui())<<64 | lo;
}

constexpr int MAX=127, HEIGHT=60;
static W bin[MAX+1][MAX+1];
static vector<W> law[MAX+1][MAX+1];
static void init() {
    bin[0][0]=1;
    for (int n=1;n<=MAX;n++) {
        bin[n][0]=1;
        for(int i=1;i<=n;i++) bin[n][i]=bin[n-1][i-1]+bin[n-1][i];
    }
}
static const vector<W>& weights(int a,int b) {
    auto &v=law[a][b];
    if (v.empty()) {
        v.resize(1+a+3*b);
        for(int i=0;i<=a;i++)
            for(int j=0;j<=b;j++)
                v[i+3*j]+=bin[a][i]*bin[b][j];
    }
    return v;
}
struct Level {
    int a=0,b=0;
    int u=0,v=0;
    W ra=0,rb=0;
    // Four old rows of type 11111 have weights 20,30,1 before
    // removing the pivot. Enumerate these very small patterns directly.
    int n=0,raw=0,extra[3]={};
    vector<W> tiny;
    void append(int w,int x) {
        need(n<3,"rare pattern too wide");
        raw|=x<<n;extra[n++]=w;
        if(tiny.empty())tiny.push_back(1);
        int start=tiny.size();
        tiny.resize(start+w);
        for(int i=start-1;i>=0;i--)tiny[i+w]+=tiny[i];
    }
    int value(int mask) const {
        int s=0;
        for(int j=0;j<n;j++)if(mask&(1<<j))s+=extra[j];
        return s;
    }
    const vector<W>& lawAt() const { return n ? tiny : weights(a,b); }
    int weight() const { return n ? int(tiny.size())-1 : a+3*b; }
    int selected() const { return n ? value(raw) : u+3*v; }
    // Sort by number of triples, then by the two subset indices.
    W before() const {
        if (n) {
            W pos=0;
            for(int i=0;i<raw;i++)pos+=value(i)==selected();
            return pos;
        }
        W r=ra*bin[b][v]+rb;
        for(int j=0;j<v;j++) {
            int i=selected()-3*j;
            if (i<=a)r+=bin[a][i]*bin[b][j];
        }
        return r;
    }
    void select(int t,W index) {
        if (n) {
            for(int j=0;j<(1<<n);j++)if(value(j)==t) {
                if(!index){raw=j;return;}
                --index;
            }
            throw std::runtime_error("rare index");
        }
        for(int j=0;j<=b && 3*j<=t;j++) {
            int i=t-3*j;
            if (i>a)continue;
            W m=bin[a][i]*bin[b][j];
            if (index>=m){index-=m;continue;}
            u=i;v=j;
            ra=index/bin[b][j];
            rb=index%bin[b][j];
            return;
        }
        throw std::runtime_error("subset index");
    }
};
static void add(Z &to,const Z& from,W mult) {
    if (mult==0 || from==0)return;
    if (mult==1) mpz_add(to.get_mpz_t(),to.get_mpz_t(),from.get_mpz_t());
    else if (!(mult>>64))
        mpz_addmul_ui(to.get_mpz_t(),from.get_mpz_t(),N(mult));
    else {
        Z factor=wide(mult);
        mpz_addmul(to.get_mpz_t(),from.get_mpz_t(),factor.get_mpz_t());
    }
}

struct Field { int shift,odd,d; N x; };
struct Row {
    int n;
    bool old;
    N total;
    Field f[MAX];
};
struct Answer { Z card,rank; };
struct Carry {
    Level layer[HEIGHT];
    int height,cap[HEIGHT+1],state[HEIGHT+1];
    vector<Z> dp[HEIGHT+1],direct;
    void start(const Row &r, bool encode) {
        height=0;
        for(int i=0;i<r.n;i++)
            height=std::max(height,r.f[i].d+r.f[i].shift);
        need(height<=HEIGHT,"column limit");
        std::fill_n(layer,height,Level{});
        for (int i=0;i<r.n;i++) {
            const Field &f=r.f[i];
            for(int j=0;j<f.d;j++){
                Level &d=layer[f.shift+j];
                int x=(f.x>>j)&1;
                if(r.n<=3)d.append(f.odd,x);
                else if(f.odd==1){
                    if (x)d.ra+=bin[d.a][++d.u];
                    d.a++;
                } else {
                    if (x)d.rb+=bin[d.b][++d.v];
                    d.b++;
                }
            }
        }
        cap[0]=state[0]=0;
        for(int k=0;k<height;k++){
            cap[k+1]=(cap[k]+layer[k].weight())/2;
            if(encode){
                int y=state[k]+layer[k].selected();
                need((y&1)==int((r.total>>k)&1),"incorrect source parity");
                state[k+1]=y/2;
            }
        }
        need(r.total>>height<=N(cap[height]),"total above support");
        if(encode)need(r.total>>height==N(state[height]),"incorrect source sum");
    }
    // Independent forward count. Add each labelled digit separately.
    Z forward(const Row& r) {
        direct.resize(6*MAX+1);
        direct[0]=1;
        for (int k=0;k<height;k++){
            int top=cap[k];
            const Level &d=layer[k];
            for(int j=0;j<d.a+d.b+d.n;j++){
                int w=d.n?d.extra[j]:(j<d.a?1:3);
                for(int l=1;l<=w;l++)direct[top+l]=0;
                for(int l=top;l>=0;l--)direct[l+w]+=direct[l];
                top+=w;
            }
            int parity=(r.total>>k)&1;
            for(int j=0;j<=cap[k+1];j++) {
                int i=2*j+parity;
                if (i<=top)direct[j]=direct[i];
                else direct[j]=0;
            }
        }
        return direct[r.total>>height];
    }
    // Reverse count. Group simultaneous digits by the weighted total t.
    Answer reverse(const Row& r,bool encode) {
        Z rank=0;
        for(int k=0;k<=height;k++)
            if(dp[k].size()<=size_t(cap[k]))dp[k].resize(cap[k]+1);
        for(int j=0;j<=cap[height];j++)dp[height][j]=N(j)==(r.total>>height)?1:0;
        for(int k=height-1;k>=0;k--){
            const auto &d=layer[k];
            const auto &counts=d.lawAt();
            const auto &next=dp[k+1];
            int e=(r.total>>k)&1;
            for(int c=0;c<=cap[k];c++){
                Z &out=dp[k][c];
                out=0;
                for(int t=e^(c&1);t<=d.weight();t+=2)
                    add(out,next[(t+c)/2],counts[t]);
            }
            if(encode){
                int c=state[k];
                for(int t=e^(c&1);t<d.selected();t+=2)
                    add(rank,next[(t+c)/2],counts[t]);
                W index=d.before();
                need(index<counts[d.selected()],"ordering");
                add(rank,next[state[k+1]],index);
                need(rank<dp[k][c],"rank outside fibre");
            }
        }
        return {dp[0][0],rank};
    }

    void unrank(Row &r,Z rank) {
        need(rank>=0 && rank<dp[0][0],"ordinal outside range");
        int c=0;
        for(int k=0;k<height;k++) {
            Level &d=layer[k];
            const auto &counts=d.lawAt();
            int t=((r.total>>k)&1)^(c&1);
            for(;t<=d.weight();t+=2){
                if (!counts[t])continue;
                int next=(c+t)/2;
                const Z &tail=dp[k+1][next];
                Z block=tail*wide(counts[t]);
                if(rank<block){
                    Z index;
                    mpz_tdiv_qr(index.get_mpz_t(),rank.get_mpz_t(),rank.get_mpz_t(),tail.get_mpz_t());
                    d.select(t,narrow(index));
                    c=next;
                    break;
                }
                rank-=block;
            }
            need(t<=d.weight(),"invalid carry branch");
        }
        need(rank==0 && N(c)==r.total>>height,"terminal carry");
        for (int i=r.n-1;i>=0;i--){
            Field &f=r.f[i];
            f.x=0;
            for(int j=0;j<f.d;j++){
                Level &d=layer[f.shift+j];
                if(r.n<=3) {
                    need(d.n>0 && d.extra[d.n-1]==f.odd,"rare ordering");
                    f.x|=N((d.raw>>--d.n)&1)<<j;
                    continue;
                }
                int &size=f.odd==1?d.a:d.b;
                int &ones=f.odd==1?d.u:d.v;
                W &pos=f.odd==1?d.ra:d.rb;
                need(size>=1 && ones>=0 && ones<=size && pos<bin[size][ones],"subset rank");
                if(pos>=bin[--size][ones]) {
                    pos-=bin[size][ones];
                    --ones;
                    f.x|=N(1)<<j;
                }
            }
        }
        W sum=0;
        for (int i=0;i<r.n;i++)
            sum+=W(r.f[i].x)*(r.f[i].odd<<r.f[i].shift);
        need(sum==r.total,"decoded sum");
    }
};

using Byte=unsigned char;
static void readBytes(void* data,size_t n) {
    if(n)need(std::fread(data,1,n,stdin)==n,"truncated input");
}
static void writeBytes(const void* data,size_t n) {
    if(n)need(std::fwrite(data,1,n,stdout)==n,"write failure");
}
static N get64() {
    Byte b[8];
    readBytes(b,8);
    N x=0;
    for(int j=7;j>=0;j--)x=(x<<8)|b[j];
    return x;
}
static void put64(N x) {
    Byte b[8];
    for(int j=0;j<8;j++){b[j]=x&255;x>>=8;}
    writeBytes(b,8);
}
static Z getZ(size_t n) {
    vector<Byte> b(n);
    readBytes(b.data(),n);
    Z z;
    if(n)mpz_import(z.get_mpz_t(),n,-1,1,0,0,b.data());
    return z;
}
static void putZ(const Z &z,size_t n) {
    vector<Byte> b(n);
    need(z>=0 && (!z || mpz_sizeinbase(z.get_mpz_t(),2)<=8*n),"output size");
    size_t written=0;
    if(z)mpz_export(b.data(),&written,-1,1,0,0,z.get_mpz_t());
    need(written<=n,"output width");
    writeBytes(b.data(),n);
}
static void putNat(const Z& z) {
    N n=(mpz_sizeinbase(z.get_mpz_t(),2)+7)/8;
    put64(n);putZ(z,n);
}
static Row readRow(bool encode) {
    Row r{};
    int n=std::getc(stdin);
    int prior=std::getc(stdin);
    need(n>=0 && n<=MAX && (prior==0 || prior==1),"row header");
    r.n=n;r.old=prior;
    r.total=get64();
    for(int i=0;i<n;i++) {
        int a=std::getc(stdin);
        int d=std::getc(stdin);
        need(0<a && a<=30 && d>0 && d<=HEIGHT,"column");
        int s=__builtin_ctz(unsigned(a));
        a>>=s;
        N x=encode?get64():0;
        need((a==1 || a==3 || (n<=3 && (a==5 || a==15))) && s+d<=HEIGHT && x<(N(1)<<d),"field range");
        r.f[i]={s,a,d,x};
    }
    return r;
}

// Adjacent intervals of rows are combined in a balanced product tree.
struct Tree {
    vector<vector<Z>> v;
    void push(vector<Z> base) {
        v.emplace_back(std::move(base));
        while(v.back().size()>1) {
            const auto &old=v.back();
            vector<Z> next((old.size()+1)/2);
            for(size_t j=0;j+1<old.size();j+=2)next[j/2]=old[j]*old[j+1];
            if (old.size()%2)next.back()=old.back();
            v.emplace_back(std::move(next));
        }
    }
    Z merge(vector<Z> digits) const {
        for(size_t i=0;i+1<v.size();i++) {
            need(digits.size()==v[i].size(),"rank roster");
            vector<Z> next((digits.size()+1)/2);
            for(size_t j=0;j+1<digits.size();j+=2)
                next[j/2]=digits[j]*v[i][j+1]+digits[j+1];
            if(digits.size()%2)next.back().swap(digits.back());
            digits=std::move(next);
        }
        need(digits.size()==1 && digits[0]<v.back()[0],"joint rank");
        return std::move(digits[0]);
    }
    vector<Z> split(Z code) const {
        need(code>=0 && code<v.back()[0],"noncanonical code");
        vector<Z> digits(1);digits[0].swap(code);
        for(size_t i=v.size()-1;i>0;i--) {
            const auto &base=v[i-1];
            vector<Z> next(base.size());
            for(size_t j=0;j+1<base.size();j+=2)
                mpz_tdiv_qr(next[j].get_mpz_t(),next[j+1].get_mpz_t(),digits[j/2].get_mpz_t(),
                            base[j+1].get_mpz_t());
            if(base.size()%2)next.back().swap(digits.back());
            digits=std::move(next);
        }
        return digits;
    }
};

static void done() {
    need(std::getc(stdin)==EOF && !std::ferror(stdin),"trailing input");
}
static int work(const std::string &mode) {
    const bool check=mode=="test";
    const bool encode=mode=="encode" || check;
    if (mode=="version") {
        std::printf("GMP %s word %zu bits\n",gmp_version,8*sizeof(N));
        return 0;
    }
    const N n=get64();
    if(mode=="joint"){
        need(n==7,"seven moduli");
        vector<Z> base;
        for(int i=0;i<7;i++){
            N count=get64();
            need(count>0 && count<=18000000,"modulus");
            base.push_back(getZ(count));need(base.back()>0,"nonpositive product");
        }
        done();
        Tree tree;
        tree.push(std::move(base));
        put64(bits(tree.v.back()[0]));
        putNat(tree.v.back()[0]);
        return 0;
    }
    need(n>0 && n<=100000 && (encode || mode=="decode"),"invocation");
    init();
    Carry solver;
    vector<Row> rows;
    if (!encode)rows.reserve(n);
    vector<Z> counts(n),ranks(n);
    N sum[2]={},pop[2]={};
    for(N k=0;k<n;k++){
        Row r=readRow(encode);
        solver.start(r,encode);
        if(encode){
            auto t=solver.reverse(r,true);
            ranks[k].swap(t.rank); counts[k].swap(t.card);
            if(check){
                need(counts[k]==solver.forward(r),"count disagreement");
                Row other=r;
                solver.unrank(other,ranks[k]);
                for(int i=0;i<r.n;i++)need(other.f[i].x==r.f[i].x,"failed check");
                putNat(counts[k]);putNat(ranks[k]);
            }
        } else {
            counts[k]=solver.forward(r);
            rows.push_back(r);
        }
        sum[r.old]+=bits(counts[k]);
        pop[r.old]++;
    }
    Tree tree;
    tree.push(std::move(counts));
    const auto &product=tree.v.back()[0];
    N length=bits(product);
    put64(pop[0]);put64(pop[1]);put64(sum[0]);put64(sum[1]);
    put64(length);
    putNat(product);
    if(encode){
        done();
        putZ(tree.merge(std::move(ranks)),(length+7)/8);
    } else {
        Z code=getZ((length+7)/8);
        done();
        ranks=tree.split(std::move(code));
        for(N k=0;k<n;k++){
            Row &r=rows[k];
            solver.start(r,false);
            auto ans=solver.reverse(r,false);
            need(ans.card==tree.v.front()[k],"two counts disagree");
            solver.unrank(r,ranks[k]);
            for(int j=0;j<r.n;j++)put64(r.f[j].x);
        }
    }
    return 0;
}
int main(int argc,char **argv) {
    try {
        need(argc==2,"use encode, decode, test, joint or version");
        int rc=work(argv[1]);
        need(std::fflush(stdout)==0,"flush failure");
        return rc;
    } catch (const std::exception& e) {
        std::fprintf(stderr,"cells: %s\n",e.what());return 2;
    }
}
