#include "base.hpp"
map<array<int,4>,tally> stats7;
map<mask,int> kinds;
void test(mask b,int size,int a[][15],int forms[][15],vector<mask>&hs,int sing){
    form f[5];for(int k=0;k<5;k++)f[k]=lift(forms[k]);
    int c=0;
    for(auto s:hs){
        config cfg(b,s,f);
        c|=(1<<(2*cfg.rank+cfg.inP));
        mask w=0;
        for(int i=0;i<120;i++){
            auto t=tables[i];
            mask z=t[0][s&127]|t[1][(s>>7)&127]|t[2][(s>>14)&127]|t[3][(s>>21)&127]|t[4][s>>28];
            w=max(w,z);
        }
        kinds[w]++;
    }
    auto&r=stats7[{c,sing,(int)hs.size(),0}];r.example=b;++r.reps;r.size+=size;
}
int main(){
    init();make_test(checkDen);dfs(0,0,0);
    printf("all %d/%d S-kinds %lu\n",candidates,noncandidates,kinds.size());
    for(auto&[m,t]:stats7)printf("%d %d %d reps %lld total %lld ex %lld\n",m[0],m[1],m[2],t.reps,t.size,(I)t.example);
}
