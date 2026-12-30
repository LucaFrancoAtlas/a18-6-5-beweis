#ifdef __BMI2__
#include <immintrin.h>
#endif
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <ctime>
#include <vector>
#include <stdexcept>
using namespace std;
void check(bool v){if(!v)throw runtime_error("invalid input or size");}
int pc(int w){return __builtin_popcount(w);}
using F=vector<int>;
constexpr int X=1<<17,Y=1<<16;
int rankOf(const F& blocks,int p){
    int d[18]={},n=0;
    for(int w:blocks)if(w&p){
        ++n;
        for(int j=w^p;j;j&=j-1)d[__builtin_ctz(j)]++;
    }
    check(n==20);
    int k=0;
    for(int i=0;i<18;i++)if((1<<i)!=p&&d[i]<5)k++;
    return k;
}
// Enumerate cliques by coloring the current subgraph. No ordering assumptions.
template<int N> struct Cliques{
    using Bits=bitset<N>;
    Bits adj[N];
    int path[21],m;
    template<class Emit> void visit(Bits P,int k,Emit& emit){
        if(!k){emit(path);return;}
        if((int)P.count()<k)return;
        Bits tail=P;
        for(int i=1;i<k;i++){
            Bits layer=tail;
            for(size_t j=layer._Find_first();j<N;j=layer._Find_next(j)){
                tail.reset(j);
                layer &= ~adj[j];
            }
            if(tail.none())return;
        }
        for(size_t j=tail._Find_first();j<N;j=tail._Find_next(j)){
            P.reset(j);path[k-1]=j;
            visit(P&adj[j],k-1,emit);
        }
    }
    template<class Emit> void run(const F& words,int k, Emit emit){
        m=words.size();check(m<=N&&k>=0&&k<=20);
        Bits P;
        for(int i=0;i<m;i++){
            P.set(i);adj[i].reset();
            for(int j=0;j<i;j++)if(pc(words[i]&words[j])<=2){
                adj[i].set(j);adj[j].set(i);
            }
        }
        visit(P,k,emit);
    }
};
constexpr int N=512;
using B=bitset<N>;
struct Option{B own,bad;};
long long second,kept,third,retained,vis[7],closecalls,leaves;
int peakD,peakZ,peakO;
F fixed35,D;
B conflicts[N];
vector<Option> options[16];
using Domains=array<vector<int>,16>;
Domains active[7];
int target=70,excluded=0;
B all;
int chosen[40];
long long nodes,forced,pruned;
void reduce(B P,int k){
    ++nodes;
    if(k==0){
        F out=fixed35;
        for(int i=1;i<=target-35;i++)out.push_back(D[chosen[i]]);
        for(int w:out)check(pc(w)==5);
        for(int i=0;i<target;i++)for(int j=0;j<i;j++)check(pc(out[i]&out[j])<=2);
        cout<<"WITNESS";for(int w:out)cout<<" "<<w;cout<<endl;exit(42);
    }
    if(int(P.count())<k)return;
    B rest=P;
    for(int i=1;i<k;i++){
        size_t v=rest._Find_first();B layer=rest&conflicts[v];
        rest.reset(v);
        bool dom=true;
        while(layer.any()){
            size_t u=layer._Find_first();rest.reset(u);layer.reset(u);
            if((layer&~conflicts[u]).any())dom=false;
            layer &= conflicts[u];
        }
        if(rest.none()){pruned++;return;}
        if(i==1&&dom){
            ++forced;chosen[k]=v;
            reduce(rest,k-1);return;
        }
    }
    for(size_t j=rest._Find_first();j<N;j=rest._Find_next(j)){
        P.reset(j);chosen[k]=j;reduce(P&~conflicts[j],k-1);
    }
}
using U=uint64_t;
U edges[64];
int labels[64];
int first(U x){return __builtin_ctzll(x);}
int card(U x){return __builtin_popcountll(x);}
// Compact representation of the restricted conflict graph.
void small(U P,int k){
    ++nodes;
    if(k==0){reduce(B{},0);return;}
    if(card(P)<k)return;
    U rest=P;
    for(int i=1;i<k;i++){
        int v=first(rest);rest&=rest-1;
        U group=rest&edges[v];
        bool dom=true;
        while(group){
            int u=first(group);rest&=~(U(1)<<u);group&=group-1;
            if(group&~edges[u])dom=false;
            group&=edges[u];
        }
        if(!rest){++pruned;return;}
        if(i==1&&dom){
            ++forced;chosen[k]=labels[v];small(rest,k-1);return;
        }
    }
    while(rest){
        int j=first(rest);rest&=rest-1;P&=~(U(1)<<j);
        chosen[k]=labels[j];small(P&~edges[j],k-1);
    }
}
U rows[N][N/64];
void compact(B P,int k){
    if(P.count()>64){reduce(P,k);return;}
    int n=0;
    U parts[N/64]={};
    for(size_t j=P._Find_first();j<N;j=P._Find_next(j)){
        labels[n++]=j;parts[j/64]|=U(1)<<(j%64);
    }
    for(int i=0;i<n;i++){
        U e=0;
#ifdef __BMI2__
        for(int j=N/64-1;j>=0;j--){
            int c=card(parts[j]);
            U z=_pext_u64(rows[labels[i]][j],parts[j]);
            e=c==64?z:(e<<c)|z;
        }
#else
        for(int j=0;j<n;j++)if(conflicts[labels[i]][labels[j]])e|=U(1)<<j;
#endif
        edges[i]=e;
    }
    small(n==64?~U(0):(U(1)<<n)-1,k);
}

void join(int depth,int centers,B own,B bad){
    ++vis[depth];
    if(depth>0){
        B P=all&~(own|bad);
        if(int(P.count())+int(own.count())<target-35){++closecalls;return;}
        if(depth>=2||P.count()<=53){
            ++leaves;int k=target-35;check(int(own.count())<=k);
            for(size_t j=own._Find_first();j<N;j=own._Find_next(j))chosen[k--]=j;
            compact(P,k);
            return;
        }
        for(int a=centers;a;a&=a-1){
            int q=__builtin_ctz(a);
            auto& v=active[depth][q];v.clear();
            for(int id:active[depth-1][q])if((options[q][id].own&bad).none())v.push_back(id);
            if(v.empty()){
                centers^=1<<q;
                if(pc(centers)<6-depth)return;
            }
        }
    }
    auto& now=active[depth];
    while(pc(centers)>=6-depth){
        int p=__builtin_ctz(centers);
        for(int a=centers;a;a&=a-1){
            int q=__builtin_ctz(a);
            if(now[q].size()<now[p].size())p=q;
        }
        centers^=1<<p;
        for(int id:now[p]){
            auto &o=options[p][id];
            join(depth+1,centers,own|o.own,bad|o.bad);
        }
    }
}
void project(const F& pool,int K){
    D.clear();
    for(int w:pool){
        bool ok=true;
        for(int j=20;j<35;j++)if(pc(w&fixed35[j])>2){ok=false;break;}
        if(ok)D.push_back(w);
    }
    int n=D.size();check(n<=N);peakD=max(peakD,n);all.reset();for(int i=0;i<n;i++)all.set(i);
    for(int i=0;i<n;i++){
        conflicts[i].reset();
        for(int j=0;j<i;j++)if(pc(D[i]&D[j])>2){
            conflicts[i].set(j);conflicts[j].set(i);
        }
    }
    for(int i=0;i<n;i++){
        for(int j=0;j<N/64;j++)rows[i][j]=0;
        for(size_t j=conflicts[i]._Find_first();j<N;j=conflicts[i]._Find_next(j))rows[i][j/64]|=U(1)<<(j%64);
    }
    int centers=0;F ids,words,through;
    for(int p=0;p<16;p++){
        if(excluded>>p&1)continue;
        ids.clear();words.clear();through.clear();
        for(int j=0;j<n;j++)if(D[j]>>p&1){ids.push_back(j);words.push_back(D[j]);}
        for(int w:fixed35)if(w>>p&1)through.push_back(w);
        int k=20-through.size();
        auto &v=options[p];v.clear();active[0][p].clear();
        peakZ=max(peakZ,(int)ids.size());
        auto save=[&](int* path){
            ++third;
            for(int i=0;i<k;i++)through.push_back(words[path[i]]);
            int r=rankOf(through,1<<p);
            through.resize(20-k);
            if(r>K)return;
            ++retained;
            Option opt{};
            for(int i=0;i<k;i++){
                int id=ids[path[i]];
                opt.own.set(id);opt.bad|=conflicts[id];
            }
            active[0][p].push_back(v.size());v.push_back(opt);
        };
        if(words.size()<=64)Cliques<64>().run(words,k,save);
        else if(words.size()<=128)Cliques<128>().run(words,k,save);
        else Cliques<N>().run(words,k,save);
        if(!v.empty())centers|=1<<p;
        peakO=max(peakO,(int)v.size());
    }
    if(pc(centers)>=6)join(0,centers,B{},B{});
}
int main(int argc,char**argv){
    check(argc==4||argc==5);
    int t,b,pos;ifstream in(argv[1]);check(bool(in));
    if(argc==5){target=atoi(argv[4]);check(target==69);}
    else{
        int u,v; ifstream masks("masks");
        while(true){
            check(bool(masks>>u>>v>>excluded));
            if(u==atoi(argv[2])&&v==atoi(argv[3]))break;
        }
    }
    while(in>>t>>b>>pos){
        F base;
        for(int i=0;i<5;i++)base.push_back(X|Y|(7<<(3*i)));
        for(int i=0,w;i<15;i++){check(bool(in>>w));base.push_back(X|w);}
        if(t!=atoi(argv[2])||b!=atoi(argv[3]))continue;
        int K=rankOf(base,X);
        F pool,y;
        for(int w=1;w<2*Y;w++)if(pc(w)==5){
            bool ok=true;
            for(int a:base)if(pc(a&w)>2){ok=false;break;}
            if(ok)((w&Y)?y:pool).push_back(w);
        }
        cerr<<t<<"-"<<b<<" y="<<y.size()<<" pool="<<pool.size()<<endl;
        Cliques<320>().run(y,15,[&](int* path){
            second++;
            fixed35=base;
            for(int j=0;j<15;j++)fixed35.push_back(y[path[j]]);
            if(rankOf(fixed35,Y)>K)return;
            ++kept;
            project(pool,K);
        });
        cout<<t<<" "<<b<<" "<<K<<" "<<second<<" "<<kept<<" "<<third<<" "<<retained;
        cout<<" "<<vis[0]<<" "<<vis[1]<<" "<<vis[2]<<" "<<nodes<<" "<<forced<<" "<<pruned;
        cout<<" "<<closecalls<<" "<<leaves<<" "<<peakD<<" "<<peakZ<<" "<<peakO<<endl;
        cerr<<"CPU "<<double(clock())/CLOCKS_PER_SEC<<"\n";
        return 0;
    }
    return 2;
}
