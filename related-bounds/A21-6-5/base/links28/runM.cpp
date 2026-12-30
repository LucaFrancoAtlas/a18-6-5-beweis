#include <bits/stdc++.h>
using namespace std;
using m=unsigned;
int pc(m a){return __builtin_popcount(a);}
int low(m a){return __builtin_ctz(a);}
constexpr m n=18, all=(1u<<n)-1;
m adj[n],bl[29];int root,ng;int Gperm[600][18];long long tested,chosen;
bool minimal(int left){
   tested++;
   int len=16-left;
   array<m,4> old{},now{};assert(0<=len&&len<=4);
   for(int i=0;i<len;i++)old[i]=bl[left+i];
   sort(old.begin(),old.end());
   for(int j=0;j<ng;j++){
      now={};
      for(int i=0;i<len;i++)for(m p=bl[left+i];p;p&=p-1)now[i]|=1u<<Gperm[j][low(p)];
      sort(now.begin(),now.end());if(now<old)return false;
   }
   chosen++;return true;
}
 long long nodes,ans,steps; int idx;
void rec(m active,int left,int spare);
void cover(m active,int left,int spare,int x,m cand,int needed){
    if(spare<0)return;
    ++steps;
    if(needed==0){
        if(x==root && !minimal(left))return;
        m u=1u<<x;
        for(m a=adj[x];a;a&=a-1){
            auto v=adj[low(a)];
            if(pc(v)%3==0)spare--;
            if(v==u)active^=a&-a;
            adj[low(a)]=v^u;
        }
        if(spare>=0)rec(active^u,left,spare);
        for(m a=adj[x];a;a&=a-1)adj[low(a)]^=u;
        return;
    }
    while(pc(cand)>=3*needed){
        int y=low(cand);m v=1u<<y;
        cand^=v;
        m pairs=adj[y]&cand;
        for(m b=pairs;b;b&=b-1){
            int z=low(b);m w=1u<<z;
            for(m c=(b^w)&adj[z];c;c&=c-1){
                int t=low(c);m r=1u<<t;
                m f=(1u<<x)|v|w|r;
                bl[left-1]=f;
                adj[x]^=f^(1u<<x);adj[y]^=f^v;adj[z]^=f^w;adj[t]^=f^r;
                m u=active;
                if(!adj[y])u^=v;if(!adj[z])u^=w;if(!adj[t])u^=r;
                cover(u,left-1,spare,x,cand^w^r,needed-1);
                adj[x]^=f^(1u<<x);adj[y]^=f^v;adj[z]^=f^w;adj[t]^=f^r;
            }
        }
        if(spare==0 && pc(adj[y])%3==0)return;
    }
}
void rec(m active,int left,int spare){
    nodes++;
    if(left==0){
        ans++;for(int j=0;j<29;j++)if(j!=16)cout<<bl[j]<<' ';cout<<'\n';return;
    }
    if(pc(active)<4)return;
    int x=-1,s=1000;
    for(m a=active;a;a&=a-1){
        int i=low(a);int d=pc(adj[i]);assert(d);
        int score=d*2+(d%3!=0);
        if(score<s){s=score;x=i;}
    }
    if(active==all&&left==16)x=root;int cap=pc(adj[x])/3;
    for(int k=min(cap,left);k>=max(0,cap-spare);k--)cover(active,left,spare-(cap-k),x,adj[x],k);
}
int main(int argc,char**argv){
    cin.tie(nullptr);ios::sync_with_stdio(false);
    int G[7][6]={{7,7,7,56,56,56},{7,7,11,52,56,56},{7,7,25,42,52,56},{7,11,13,50,52,56},{7,11,21,42,52,56},{7,11,21,44,50,56},{7,11,28,44,49,50}};
    for(idx=0;idx<7;idx++){
        if(argc>1 && idx!=atoi(argv[1]))continue;
        int *M=G[idx]; vector<pair<int,int>> V;
        for(int i=0;i<6;i++)for(m p=M[i];p;p&=p-1)V.emplace_back(i,low(p));
        fill(adj,adj+n,0u);
        for(int i=0;i<6;i++)bl[17+i]=1<<18,bl[23+i]=1<<19;
        for(int i=0;i<18;i++){
            bl[17+V[i].first]|=1<<i;bl[23+V[i].second]|=1<<i;
            for(int j=0;j<18;j++) if(V[i].first!=V[j].first && V[i].second!=V[j].second)adj[i]|=(1u<<j);
        }
        ifstream file("aut"+to_string(idx));
        file>>root>>ng;assert(file&&ng>0&&ng<=600);
        for(int p=0;p<ng;p++){
            int seen=0;for(int &u:Gperm[p]){file>>u;assert(0<=u&&u<18);seen|=1<<u;}
            assert(file&&seen==all&&Gperm[p][root]==root);
            for(int i=0;i<18;i++)for(int j=0;j<18;j++)assert(((adj[i]>>j)&1)==((adj[Gperm[p][i]]>>Gperm[p][j])&1));
        }
        auto t=clock();nodes=steps=ans=tested=chosen=0;rec(all,16,8);cerr<<"tested "<<tested<<" chosen "<<chosen<<" grid ";cerr<<idx<<" nodes="<<nodes<<" steps="<<steps<<" ans="<<ans<<" time="<<(clock()-t)/double(CLOCKS_PER_SEC)<<endl;
    }
}
