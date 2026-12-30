#include <bits/stdc++.h>
using namespace std;
using m=unsigned;
int pc(m a){return __builtin_popcount(a);}
int low(m a){return __builtin_ctz(a);}
constexpr m n=18, all=(1u<<n)-1;
m adj[n],bl[29]; long long nodes,ans,steps; int idx;

int misses[18];
void rec(m active,int left,m H,m F);
void cover(m active,int left,m H,m F,int x,m cand,int needed,m blocked){
    ++steps;
    if(needed==0){
        m u=1u<<x;
        if(adj[x]&blocked)return;
        if(u&H)F|=adj[x];else H|=adj[x];
        if(pc(H)>4||pc(F)>14)return;
        for(m a=adj[x];a;a&=a-1){
            auto j=low(a);adj[j]^=u;misses[j]++;
        }
        rec(active^u,left,H,F);
        for(m a=adj[x];a;a&=a-1){
            auto j=low(a);adj[j]^=u;misses[j]--;
        }
        return;
    }
    while(pc(cand)>=3*needed){
        m bit=cand&blocked;
        if(!bit)bit=cand;
        int y=low(bit);m v=1u<<y;
        cand^=v;
        m pairs=adj[y]&cand;
        for(m b=pairs;b;b&=b-1){
            int z=low(b);m w=1u<<z;
            for(m c=(b^w)&adj[z];c;c&=c-1){
                int t=low(c);m r=1u<<t;
                m f=(1u<<x)|v|w|r;
                bl[left-1]=f;
                adj[x]^=f^(1u<<x);adj[y]^=f^v;adj[z]^=f^w;adj[t]^=f^r;
                cover(active,left-1,H,F,x,cand^w^r,needed-1,blocked);
                adj[x]^=f^(1u<<x);adj[y]^=f^v;adj[z]^=f^w;adj[t]^=f^r;
            }
        }
        if(v&blocked)return;
    }
}
void rec(m active,int left,m H,m F){
    nodes++;
    if(!active){
        assert(!left&&pc(H)==4&&pc(F)==14);
        ans++;for(m x:bl)cout<<x<<' ';cout<<'\n';return;
    }
    if(pc(H)==4)F=all^H;
    if(pc(F)==14)H=all^F;
    int x=-1,s=1000;
    m spent=0;
    for(m a=active;a;a&=a-1){
        int i=low(a);int d=pc(adj[i]),u=1u<<i;
        int deficit=(H&u?4:1)-misses[i];
        if(d<deficit)return;
        if(!deficit)spent|=u;
        int score=d*3+(deficit==0?0:1)+(H&u?2:0);
        if(score<s){s=score;x=i;}
    }
    int d=pc(adj[x]);m u=1u<<x;
    if(!(H&u)){
        int rem=1-misses[x],k=(d-rem)/3;
        assert(rem>=0&&k*3+rem==d);
        if(k<=left&&pc(adj[x]&~(spent|F))>=rem)cover(active,left,H,F|u,x,adj[x],k,spent|F);
    }
    if(!(F&u)){
        int rem=4-misses[x],k=(d-rem)/3;
        assert(rem>=0&&(d<rem||k*3+rem==d));
        if(d>=rem&&k<=left&&pc(adj[x]&~(spent|H))>=rem)cover(active,left,H|u,F,x,adj[x],k,spent|H);
    }
}
int main(int argc,char**argv){
    cin.tie(nullptr);ios::sync_with_stdio(false);

    int overlap;
    while(cin>>idx>>overlap && overlap==14){
        int p=1<<18,q=1<<19,u=1<<16,v=1<<17;
        bl[28]=p|q|u|v;
        for(int i=0;i<10;i++){cin>>bl[18+i];bl[18+i]|=(i<5?p:q);}
        if(argc>1&&idx!=atoi(argv[1]))continue;
        for(int j=0;j<18;j++){
            adj[j]=all^(1u<<j);
            for(int i=18;i<=28;i++)if(bl[i]&(1u<<j))adj[j]&=~bl[i];
        }
        auto t=clock();nodes=steps=ans=0;misses[14]=misses[15]=1;rec(all,18,49152,196608);cerr<<idx<<" nodes="<<nodes<<" steps="<<steps<<" ans="<<ans<<" time="<<(clock()-t)/double(CLOCKS_PER_SEC)<<endl;
    }
}
