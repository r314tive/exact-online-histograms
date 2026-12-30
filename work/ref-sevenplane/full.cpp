#include "doublequiet.hpp"
#include "inputs.hpp"
map<array<int,4>,tally> stats7;
int lim=4;
void test(mask b,int size,int a[][15],int forms[][15],vector<mask>&hs,int sing){
    form f[5];for(int k=0;k<5;k++)f[k]=lift(forms[k]);
    config cfg(b,hs[0],f);
    int step=0,flags=0;
    int r=cfg.rank==3?search2(cfg,lim,step,flags,8):10+cfg.rank;
    auto&t=stats7[{sing,r,r?(step==0?0:1):flags,currentbest}];t.example=b;++t.reps;t.size+=size;
    if(!r&&t.reps<=10)printf("task 7 %d %d %lld\n",sing,currentbest,(I)b);
}
int main(int argc,char**argv){
    if(argc>1)lim=atoi(argv[1]);
    init();make_test(checkDen);dfs(0,0,0);
    printf("all %d/%d\n",candidates,noncandidates);
    int ok=0,bad=0;
    for(auto&[m,t]:stats7){
        printf("%d %d %d %d reps %lld total %lld ex %lld\n",m[0],m[1],m[2],m[3],t.reps,t.size,(I)t.example);
        if(m[1])ok+=t.reps;else bad+=t.reps;
    }
    printf("ok %d bad %d cpu %.3f\n",ok,bad,double(clock())/CLOCKS_PER_SEC);
}
