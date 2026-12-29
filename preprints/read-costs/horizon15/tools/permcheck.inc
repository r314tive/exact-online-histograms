// Read and verify the actual action of the stabilizer, using adjacent generators.
#include <string>
#include <map>
struct Perm {
    Hist letter;
    vector<int> p,x;
};
void action(Reader &f,vector<int> &r,size_t n){
    vector<bool> seen(n,false);
    r.resize(n);
    for(auto &k:r){ k=f.idx(n); require(!seen[k]); seen[k]=true; }
}
void sameBag(const Bag &a,const Bag &b,const vector<int> &map){
    require(a.sum==b.sum && a.key.size()==b.key.size());
    a.each([&](int i,Z v){
        int j=map[i];
        auto k=lower_bound(b.key.begin(),b.key.end(),j);
        require(k!=b.key.end() && *k==j && b.weight[k-b.key.begin()]==v);
    });
}
void checkFrames(const char *file,const vector<Source> &ps,const vector<Context> &xs){
    string basename(file);
    require(basename.size()>7 && basename.substr(basename.size()-7)==".txt.gz");
    basename.resize(basename.size()-7);
    Reader q((basename+".perm.gz").c_str());
    vector<Perm> perms(q.idx(121));
    require(q.number()==ps.size() && q.number()==xs.size());
    q.end();
    Hist c=xs[0].n;
    require(basename.size()>=5);
    for(int i=0;i<5;++i){
        require(basename[basename.size()-5+i]=='0'+c[i]);
        if(i) require(c[i-1]>=c[i]);
    }
    Hist I{0,1,2,3,4};
    map<Hist,int> ids;
    Hist p=I;
    do{
        bool ok=true;
        for(int i=0;i<5;++i)if(c[i]!=c[p[i]])ok=false;
        if(!ok)continue;
        int j=int(ids.size());
        require(size_t(j)<perms.size());
        ids[p]=j;
        auto &m=perms[j];
        m.letter=p;
        for(int i=0;i<5;++i)require(q.idx(5)==p[i]);
        action(q,m.p,ps.size());
        action(q,m.x,xs.size());
        q.end();
    }while(next_permutation(p.begin(),p.end()));
    q.close();
    require(ids.size()==perms.size());
    for(size_t i=0;i<ps.size();++i)require(perms[0].p[i]==int(i));
    for(size_t i=0;i<xs.size();++i)require(perms[0].x[i]==int(i));
    int gens=0;
    for(int k=0;k<4;++k){
        if(c[k]!=c[k+1])continue;
        Hist z=I;swap(z[k],z[k+1]);++gens;
        auto &g=perms[ids.at(z)];
        vector<int> out(draws.size());
        for(size_t i=0;i<draws.size();++i){
            Hist h=draws[i]; swap(h[k],h[k+1]);
            auto j=find(draws.begin(),draws.end(),h);
            require(j!=draws.end());
            out[i]=int(j-draws.begin());
        }
        // Every permutation is a product of the adjacent swaps within equal-count blocks.
        for(auto &m:perms){
            Hist gm{};
            for(int i=0;i<5;++i)gm[i]=g.letter[m.letter[i]];
            auto &t=perms[ids.at(gm)];
            for(size_t i=0;i<ps.size();++i)require(g.p[m.p[i]]==t.p[i]);
            for(size_t i=0;i<xs.size();++i)require(g.x[m.x[i]]==t.x[i]);
        }
        for(size_t i=0;i<ps.size();++i){
            auto &r=ps[i];auto &t=ps[g.p[i]];
            require(r.level==t.level && r.b==t.b);
            for(int a=0;a<6;++a){
                int b=(a?1+z[a-1]:0);
                sameBag(r.ans[a],t.ans[b],out);
                sameBag(r.next[a],t.next[b],g.p);
            }
        }
        for(size_t i=0;i<xs.size();++i){
            auto &r=xs[i];auto &t=xs[g.x[i]];
            require(r.level==t.level && r.full==t.full);
            for(int a=0;a<5;++a){
                require(r.n[a]==t.n[z[a]] && g.x[r.child[a]]==t.child[z[a]]);
            }
            sameBag(r.copies,t.copies,g.p);
            sameBag(r.grant,t.grant,g.p);
        }
    }
    vector<int> reps;
    for(size_t i=0;i<xs.size();++i)if(xs[i].rep)reps.push_back(int(i));
    vector<int> seen(xs.size(),-1);
    Reader frame((basename+".frame.gz").c_str());
    require(frame.number()==perms.size() && frame.number()==reps.size());
    frame.end();
    for(auto i:reps){
        auto &x=xs[i];require(frame.number()==Z(i));
        for(auto &m:perms){
            auto &slot=seen[m.x[i]];
            require(slot==-1 || slot==i);
            slot=i;
        }
        for(int a=0;a<5;++a){
            int r=frame.idx(reps.size());
            int gamma=frame.idx(perms.size());
            require(perms[gamma].x[x.child[a]]==reps[r]);
            if(x.level==9) require(gamma==0 && reps[r]==i);
        }
        frame.end();
    }
    frame.close();
    require(find(seen.begin(),seen.end(),-1)==seen.end());
    printf("ORBIT %s M=%zu generators=%d frame=%zu\n",file,perms.size(),gens,reps.size());
}

