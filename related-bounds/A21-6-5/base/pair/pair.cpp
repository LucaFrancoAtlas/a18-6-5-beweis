#include "head.h"
using V=array<m,30>;
using Perm=array<int,20>;
vector<Perm> G[71]; vector<m> blocks[71];
m translate(m b,const Perm&p){m r=b&(1<<20);for(m z=b&((1<<20)-1);z;z&=z-1)r|=1u<<p[__builtin_ctz(z)];return r;}
void read_data(){
 ifstream f("group.in");
 for(int t=0;t<71;t++){
  int n;f>>n;assert(f&&n>0);
  for(int j=0;j<(t<5?30:29);j++){m b;f>>b;assert(f);blocks[t].push_back(b);}
  G[t].resize(n);
  for(auto&p:G[t]){for(auto&j:p)f>>j;assert(f);}
 }
}
bool leader(V a,vector<Perm>&stab){
 for(const auto&p:stab){
    V b;for(int u=0;u<30;u++)b[u]=translate(a[u],p);
    sort(b.begin(),b.end());
    if(b<a)return false;
 }
 return true;
}
void solve(int t,int y,istream&fin,int lim){
 Pair base;int M=((1<<20)-1)^(1<<y);for(m b:blocks[t])base.add(_pext_u32(b,M));
 int row=0,leaders=0,passes=0,full=0;
 vector<Perm>stab;
 for(auto&p:G[t]){assert(p[y]>=y);if(p[y]==y)stab.push_back(p);}
 V a;long long ns=nodes;int called=0;
 while(fin>>a[0]){
    for(int i=1;i<30;i++)fin>>a[i];assert(fin);
    int id=row++;if(!leader(a,stab))continue;leaders++;full+=a[0]!=0;
    Pair p=base;for(m b:a)if(b&&!(b>>20&1))p.add(_pext_u32(b,M));
    vector<pair<int,int>> A;for(int w=0;w<19;w++)A.push_back({p.count(w)+12*p.D[w],w});sort(A.begin(),A.end());
    int need=1+(t<5)+(a[0]!=0);
    vector<int> failed;
    long long src=nodes;
    for(int budget:{lim,4*lim,50*lim}){
      for(auto [score,w]:A){
        if(find(failed.begin(),failed.end(),w)!=failed.end())continue;
        cutoff=nodes+budget;called++;
        int z=p.test(w,28);
        if(!z)failed.push_back(w);
        if((int)failed.size()==need)break;
      }
      if((int)failed.size()==need)break;
    }
    cout<<t<<" "<<y<<" "<<id<<" "<<need<<" "<<nodes-src;
    for(int a:failed)cout<<" "<<a;
    if((int)failed.size()!=need){passes++;cout<<" OPEN";}
    cout<<"\n";
 }
 cerr<<t<<" "<<y<<" "<<row<<" "<<leaders<<" "<<full<<" "<<called<<" "<<nodes-ns<<" "<<passes<<" "<<clock()/double(CLOCKS_PER_SEC)<<endl;
}
int main(int argc,char**argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);init();read_data();mode=1;
 int t=atoi(argv[1]);int y=atoi(argv[2]);int lim=atoi(argv[3]);
 solve(t,y,cin,lim);
}
