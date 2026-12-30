// Independent check on counts for the seven frozen witnesses.
// Keep all coefficients, including even ones, in their original units.
// No GMP, subset ranking, decoder tables, logs or split hints.
#include <cstdint>
#include <cstdio>
#include <algorithm>
using N=std::uint64_t;
struct Bound{N lo=0,hi=0;};
static N read_integer() {
    N n=0;
    for(int i=0;i<8;i++){
        int x=std::getc(stdin);
        if (x==EOF)return UINT64_MAX;
        n|=N(x)<<(8*i);
    }
    return n;
}
int main() {
    for(;;) {
        int n=std::getc(stdin);
        if(n==EOF)return std::ferror(stdin)?2:0;
        if(n>127)return 2;
        N t=read_integer();
        int a[127],d[127],height=0,weight=0;
        for(int i=0;i<n;i++){
            // Input order is (number of bits, coefficient).
            d[i]=std::getc(stdin); a[i]=std::getc(stdin);
            if(a[i]<1 || a[i]>120 || d[i]<1 || d[i]>60)return 2;
            weight+=a[i];
            height=std::max(height,d[i]);
        }
        if(weight>127)return 2;
        int exponent=0,top=0;
        Bound v[256];
        v[0]={1,1};
        for(int col=0;col<height;col++) {
            int steps=0;
            for(int i=0;i<n;i++)if(col<d[i]) {
                // Both endpoints start below 2^54. Eight additions can
                // multiply the largest endpoint by at most 2^8.
                int w=a[i];
                if(top+w>=256)return 2;
                std::fill(v+top+1,v+top+1+w,Bound{});
                for(int j=top;j>=0;j--){
                    v[j+w].lo+=v[j].lo;
                    v[j+w].hi+=v[j].hi;
                }
                top+=w;
                if(++steps==8){
                    N peak=0;
                    for(int j=0;j<=top;j++)peak=std::max(peak,v[j].hi);
                    if (peak >= (N(1)<<62))return 2;
                    if (peak >= (N(1)<<54)) {
                        for(int j=0;j<=top;j++){
                            v[j].lo>>=9;
                            v[j].hi=(v[j].hi+511)>>9;
                        }
                        exponent+=9;
                    }
                    steps=0;
                }
            }
            if(top<int(t&1))return 2;
            top=(top-int(t&1))/2;
            N peak=0;
            for(int i=0;i<=top;i++){
                v[i]=v[2*i+(t&1)];
                peak=std::max(peak,v[i].hi);
            }
            if (peak >= (N(1)<<62))return 2;
            if (peak >= (N(1)<<54)) {
                for(int j=0;j<=top;j++){
                    v[j].lo>>=9;
                    v[j].hi=(v[j].hi+511)>>9;
                }
                exponent+=9;
            }
            t>>=1;
        }
        if(t>N(top) || !v[t].hi || v[t].lo>v[t].hi)return 2;
        if(std::printf("%llu %llu %d\n",(unsigned long long)v[t].lo,
                        (unsigned long long)v[t].hi,exponent)<0)return 2;
    }
}
