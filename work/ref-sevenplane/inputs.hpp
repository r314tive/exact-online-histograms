#include <fstream>
#include <sstream>
int currentbest;
int main_input(const char*path){
    init();make_test(checkDen);
    ifstream in(path);
    string s;
    while(getline(in,s))if(s.substr(0,7)=="task 7 "){
        istringstream r(s.substr(7));
        int sing,best;mask b;r>>sing>>best>>b;
        currentbest=best;
        int n=0;
        for(int i=0;i<35;i++)if(b&bit(i))row[n++]=i;
        assert(n==10);
        visit(b,1);
    }
    return 0;
}
