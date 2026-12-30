#include <bits/stdc++.h>
using namespace std;
using mask=unsigned;
const int n=18;
const mask whole=(1u<<n)-1;
using Graph=array<mask,n>;
int low(mask b){return __builtin_ctz(b);}
int cnt(mask b){return __builtin_popcount(b);}
#define FOR(i,m) for(mask _##i=(m), i; _##i && ((i=low(_##i)),true); _##i&=_##i-1)
long long ans,nodes; vector<mask> trace;
void rec(Graph &adj,mask alive,mask zero){
    ++nodes;
    if(!alive){
        assert(!zero && trace.size()==18);
        ans++;
        for(auto m:trace)cout<<m<<' ';
        cout<<'\n';
        return;
    }
    int first=-1,sc=INT_MAX;
    FOR(i,alive){
        int score=cnt(adj[i])*2 + ((zero>>i)&1);
        if(score<sc){ sc=score; first=i;}
    }
    int x=first;
    mask a=adj[x],u=1u<<x;
    if((zero&u) && !(zero&a))return;
    if(cnt(a)==1){
        assert(zero&u);
        int y=low(a);mask v=1u<<y;
        if(!(zero&v))return;
        adj[x]=0; adj[y]^=u;
        rec(adj, alive&~(u|(!adj[y]?v:0)), zero^(u|v));
        adj[x]=v;adj[y]^=u;
        return;
    }
    int other=-1,best=INT_MAX;
    FOR(i,a){
        int score=cnt(adj[i]&a)*2 + ((zero&u) && (zero>>i&1));
        if(score<best){best=score;other=i;}
    }
    int y=other;mask v=1u<<y;
    if((zero&v)&&(zero&u)){
        adj[x]^=v;adj[y]^=u;
        rec(adj,alive&~(!adj[y]?v:0),zero^(u|v));
        adj[x]^=v;adj[y]^=u;
    }
    if(best<4)return;
    mask p=a&adj[y];
    FOR(k,p){
        mask w=1u<<k;
        FOR(l,adj[k]&(_k^w)){
            mask t=1u<<l;
            mask q=u|v|w|t;
            adj[x]^=q^u;adj[y]^=q^v;adj[k]^=q^w;adj[l]^=q^t;
            mask end=alive;
            if(!adj[x])end^=u;
            if(!adj[y])end^=v;
            if(!adj[k])end^=w;
            if(!adj[l])end^=t;
            trace.push_back(q);
            rec(adj,end,zero);
            trace.pop_back();
            adj[x]^=q^u;adj[y]^=q^v;adj[k]^=q^w;adj[l]^=q^t;
        }
    }
}
int main(int argc,char** argv){
    int patterns[7][6]={{7,7,7,56,56,56},{7,7,11,52,56,56},{7,7,25,42,52,56},{7,11,13,50,52,56},{7,11,21,42,52,56},{7,11,21,44,50,56},{7,11,28,44,49,50}};
    for(int ii=0;ii<7;ii++){
        if(argc>1 && stoi(argv[1])!=ii)continue;
        int *M=patterns[ii]; vector<pair<int,int>> V;
        for(int i=0;i<6;i++)FOR(j,M[i])V.emplace_back(i,j);
        Graph adj={};
        for(int i=0;i<18;i++)for(int j=0;j<18;j++)
            if(V[i].first!=V[j].first && V[i].second!=V[j].second)adj[i]|=(1u<<j);
        for(auto u:adj)assert(cnt(u)==13);
        ans=nodes=0;auto t0=clock();
        cout<<"# "<<ii;for(int j=0;j<6;j++)cout<<" "<<M[j];cout<<endl;
        rec(adj,whole,whole);
        cerr<<ii<<" "<<ans<<" "<<nodes<<" "<<(clock()-t0)/double(CLOCKS_PER_SEC)<<endl;
    }
}
