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
void init(){
 int s=0;for(int g=0;g<5;g++){
   int p[]={3*g,3*g+1,3*g+2};
   do{copy(p,p+3,pm[s++]);}while(next_permutation(p,p+3));
 }
 for(int t=0;t<275;t++){
    int n;cin>>n;hs[t]=n;for(int&b:B[t])cin>>b;assert(cin);
    int rep[18];iota(rep,rep+18,0);
    for(int k=0;k<n;k++)for(int j=0;j<18;j++){int x;cin>>x;rep[j]=min(rep[j],x);}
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
void solve(int t){
 vector<Hit> H; vector<int> p={0};vector<vector<int>> E;
 int ny=0;long long eq=0,ok=0,tri=0;int maxd=0;
 for(int y:full[t]){
   Solver s(Link(t,y,B[t]),H);s.run();
   sort(H.begin()+p.back(),H.end(),[](auto&j,auto&k){return j.B<k.B;});
   H.erase(unique(H.begin()+p.back(),H.end(),[](auto&j,auto&k){return j.B==k.B;}),H.end());
   int end=H.size();E.resize(end);
   for(int iz=0;iz<ny;iz++){
     int z=full[t][iz];
     using Item=pair<array<unsigned,5>,int>;
     vector<Item>L,R;
     L.reserve(p[iz+1]-p[iz]);R.reserve(end-p.back());
     for(int i=p[iz];i<p[iz+1];i++)L.emplace_back(H[i].key(y),i);
     for(int j=p.back();j<end;j++)R.emplace_back(H[j].key(z),j);
     sort(L.begin(),L.end());sort(R.begin(),R.end());
     size_t b=0;
     for(auto &[key,i]:L){
       while(b<R.size()&&R[b].first<key)b++;
       for(size_t c=b;c<R.size()&&R[c].first==key;c++){
          eq++;
          int j=R[c].second;
          if(!H[i].compatible(H[j]))continue;
          ok++;
          for(int u:E[i])for(int v:E[j])if(u==v){tri++;cerr<<"triangle "<<t<<" "<<i<<" "<<j<<" "<<u;
        for(auto id:{i,j,u}) for(unsigned m:H[id].B)cerr<<" "<<m;
        cerr<<endl;}
          E[j].push_back(i);maxd=max(maxd,int(E[j].size()));
       }
     }
   }
   ny++;p.push_back(end);
   cout<<t<<" "<<ny<<" "<<y<<" "<<s.count<<" "<<end-p[ny-1]<<" "<<eq<<" "<<ok<<" "<<tri<<" "<<maxd<<endl;
   if(ny==16)break;
 }
 assert(ny==16);
}
int main(int argc,char**argv){
 init();for(int t=atoi(argv[1]);t<atoi(argv[2]);t+=atoi(argv[3]))solve(t);
}
