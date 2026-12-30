#include "fast.h"
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
struct Link{
 int t,r,q[17][4],map0[17];
 Link(int T,int R, array<int,22> B):t(T),r(R){
   int F[18],n=0;fill(F,F+18,-1);
   for(int b:B)if((b>>r)&1)for(int w=0;w<18;w++)if(w!=r&&(b>>w&1)){assert(F[w]<0);map0[n]=w;F[w]=n++;}
   assert(n==15);
   for(int w=0;w<18;w++)if(w!=r&&F[w]<0){map0[n]=w;F[w]=n++;}
   assert(n==17);
   int pos=0;
   for(int b:B)if(!(b>>r&1)){
     int j=0;for(int w=0;w<18;w++)if(b>>w&1)q[pos][j++]=F[w];
     assert(j==4);pos++;
   }assert(pos==17);
 }
};
int pm[30][3];
struct Rule{int a,b,off;};
struct Template{
 Link Y; Rule rules[5][68]; int len[5]={};
 // Store tight constraints as early as possible. On ties choose lexicographically.
 void order(){
   int order[5];int assigned=(1<<15)|(1<<16);
   for(int d=0;d<5;d++){
     int best=-1;
     for(int g=0;g<5;g++){
       int tri=7<<(3*g); if(assigned&tri)continue;
       int val=0;
       for(auto& q:Y.q){
         int cnt=0,used=0;
         for(int v:q){cnt+=(assigned>>v)&1;used|=(tri>>v)&1;}
         if(used)val+=cnt*(cnt-1)*100+cnt;
       }
       if(val>best){best=val;order[d]=g;}
     }
     assigned|=7<<(3*order[d]);
   }
   int ren[17];ren[15]=15;ren[16]=16;
   for(int d=0;d<5;d++)for(int k=0;k<3;k++)ren[3*order[d]+k]=3*d+k;
   for(auto& q:Y.q)for(int &v:q)v=ren[v];
 }
 Template(Link y):Y(y){order();
    for(auto&b:Y.q)for(int j=0;j<4;j++){
      int v[3],n=0; for(int i=0;i<4;i++)if(i!=j)v[n++]=b[i]>=15?b[i]-17:b[i];
      sort(v,v+3);assert(v[2]>=0);
      for(int&i:v)if(i<0)i+=17;
      rules[v[2]/3][len[v[2]/3]++]={v[0],v[1],v[2]%3};
    }
 }
};
vector<Template>T;
int ord[275],rt=0,hs[275];
array<int,22> B[275];
vector<int> full[275];using U32=unsigned;
using Perm=array<int,18>;vector<Perm> G[275];
void init(){
 int s=0;for(int g=0;g<5;g++){
   int p[]={3*g,3*g+1,3*g+2};
   do{copy(p,p+3,pm[s++]);}while(next_permutation(p,p+3));
 }
 for(int t=0;t<275;t++){
    int n;cin>>n;hs[t]=n;for(int&b:B[t])cin>>b;assert(cin);
    int rep[18];iota(rep,rep+18,0);
    G[t].resize(n);for(int k=0;k<n;k++)for(int j=0;j<18;j++){int x;cin>>x;rep[j]=min(rep[j],x);G[t][k][j]=x;}
    for(int j=0;j<18;j++){
       int deg=0;for(int b:B[t])deg+=b>>j&1;
       if(deg==5){full[t].push_back(j);if(rep[j]==j)T.emplace_back(Link(t,j,B[t]));}
    }
 }
 cerr<<T.size()<<" rooted templates"<<endl;
}
struct Hit{
 array<unsigned,22> B;
 array<unsigned,5> key(int z)const{
   array<unsigned,5> a={};int k=0;
   for(unsigned b:B)if(b>>z&1){assert(k<5);a[k++]=b;}
   return a;
 }
 bool compatible(const Hit&o)const{
   for(auto b:B)for(auto c:o.B)if(b!=c&&__builtin_popcount(b&c)>=3)return false;
   return true;
 }
};
struct Solver{
 Link x;int a[17];
 vector<Hit> &hits;Hit base;
 U32 blocked[17][17][3]={};uint64_t count=0,nodes[6]={};
 Solver(Link u,vector<Hit>& H):x(u),hits(H){
   int ix=0;for(int b:B[x.t])if(b>>x.r&1)base.B[ix++]=b|(1<<18);
   assert(ix==5);
   for(auto&b:x.q)for(int i:b)for(int j:b)if(i!=j)
      for(int k:b)if(k!=i&&k!=j&&k<15)for(int e=0;e<30;e++)for(int l=0;l<3;l++)
        if(pm[e][l]==k)blocked[i][j][l]|=1U<<e;
 }
 void test(const Template& y){
    count++;
    int bit[17];for(int i=0;i<17;i++)bit[i]=1<<x.map0[a[i]];
    int j=5;
    for(auto& b:y.Y.q)base.B[j++]=(1<<x.r)|bit[b[0]]|bit[b[1]]|bit[b[2]]|bit[b[3]];
    Hit h=base;sort(h.B.begin(),h.B.end());hits.push_back(h);
 }
 template<int d>void dfs(const Template& y,U32 left){
   nodes[d]++;
   U32 bad=0;
   for(int j=0;j<y.len[d];j++){
      auto h=y.rules[d][j];bad|=blocked[a[h.a]][a[h.b]][h.off];
      if constexpr (d==4) if((j&7)==7 && !(left&~bad))return;
   }
   U32 avail=left&~bad;
   for(;avail;avail&=avail-1){
     int e=__builtin_ctz(avail);
     copy(pm[e],pm[e]+3,a+3*d);
     if constexpr (d==4)test(y);else dfs<d+1>(y,left&~(63U<<(e/6*6)));
   }
 }
 void run(){
   for(auto& y:T)if(y.Y.t>=x.t){
     for(int k=0;k<2;k++){
       a[15]=15+k;a[16]=16-k;
       dfs<0>(y,(1U<<30)-1);
     }
   }
 }
};
struct Weak{
 const int t,r;int d=0;int img[18]={},cur[18]={},ext[18],n=0;
 int ga[5][3],gb[5][3];bool forbidden[1<<18]={};
 vector<Hit>&H;Hit h{};int count=0;
 int rem[18];vector<int> groups[18];int Q[22],ord=0;
 Weak(int tt,int rr,vector<Hit>&out):t(tt),r(rr),H(out){
   for(int b:B[t]){
      if(b>>r&1){
        h.B[d]=b|(1<<18);int k=0;
        for(int p=b^(1<<r);p;p&=p-1)ga[d][k++]=p&-p;
        d++;
      }else for(int p=b;p;p&=p-1)forbidden[b^(p&-p)]=true;
   }
   assert(d==3||d==4);
   int present=1<<r;for(int g=0;g<d;g++)for(int j=0;j<3;j++)present|=ga[g][j];
   for(int p=((1<<18)-1)^present;p;p&=p-1)ext[n++]=p&-p;
 }
 bool check(int depth){
   for(int b:groups[depth]){
     int w=0;for(int p=b;p;p&=p-1)w|=img[__builtin_ctz(p)];
     if(forbidden[w])return false;
   }
   return true;
 }
 void place(int k,int available){
   if(k==d){
     for(int i=0;i<ord;i++){
        int w=1<<r;for(int p=Q[i];p;p&=p-1)w|=img[__builtin_ctz(p)];
        h.B[i+d]=w;
     }
     Hit g=h;sort(g.B.begin(),g.B.end());H.push_back(g);count++;return;
   }
   for(int p=available;p;p&=p-1){
     int l=__builtin_ctz(p);
     for(int s=0;s<6;s++){
       for(int j=0;j<3;j++)img[gb[k][j]]=ga[l][pm[s][j]];
       if(check(n+k))place(k+1,available^(1<<l));
     }
   }
 }
 void extra(int k,int free){
   if(k==n){place(0,(1<<d)-1);return;}
   for(int p=free;p;p&=p-1){
     img[rem[k]]=ext[__builtin_ctz(p)];
     if(check(k))extra(k+1,free^(p&-p));
   }
 }
 void run(){
   for(int s=t;s<275;s++)for(int v=0;v<18;v++){
     int g=0;for(int m:B[s])g+=m>>v&1;
     if(g!=d)continue;
     int mask=(1<<v),pos=0;
     for(int m:B[s])if(m>>v&1){
       int j=0;for(int p=m^(1<<v);p;p&=p-1){int z=__builtin_ctz(p);gb[pos][j++]=z;cur[z]=n+pos;}
       pos++;mask|=m;
     }
     int end=0;
     for(int p=((1<<18)-1)^mask;p;p&=p-1){int z=__builtin_ctz(p);cur[z]=end;rem[end++]=z;}
     assert(end==n);for(auto&c:groups)c.clear();
     ord=0;
     for(int m:B[s])if(!(m>>v&1)){
        Q[ord++]=m;
        for(int p=m;p;p&=p-1){
          int b=m^(p&-p),dep=0;
          for(int q=b;q;q&=q-1)dep=max(dep,cur[__builtin_ctz(q)]);
          groups[dep].push_back(b);
        }
     }
     assert(ord==22-d);extra(0,(1<<n)-1);
   }
 }
};


