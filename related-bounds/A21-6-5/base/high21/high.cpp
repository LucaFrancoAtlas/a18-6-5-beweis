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
    if((int)failed.size()!=need){passes++;cout<<" OPEN";for(auto b:a)cout<<" "<<b;}
    cout<<"\n";
 }
 cerr<<t<<" "<<y<<" "<<row<<" "<<leaders<<" "<<full<<" "<<called<<" "<<nodes-ns<<" "<<passes<<" "<<clock()/double(CLOCKS_PER_SEC)<<endl;
}
namespace Catalogue{
using namespace std;
using U=uint64_t;
using I=unsigned;
constexpr int N=20,X=1<<20;
int pc(I x){return __builtin_popcount(x);}
int low(I x){return __builtin_ctz(x);}
#define EACH(v,M) for(I z_##v=(M),v;z_##v&&((v=low(z_##v)),true);z_##v&=z_##v-1)
struct Type{vector<I> Q;vector<int> high;};
vector<Type> V;
struct Rule{int a,b,l;};
struct Root{
 int typ,r,n=0;int lab[19];array<int,4> quads[24];vector<Rule> group[6];
 Root(int t,int y):typ(t),r(y){
   int id[20];fill(id,id+20,-1);int cnt=0;
   for(I m:V[t].Q)if((m>>y)&1) {EACH(j,m^(1<<y)){assert(id[j]<0);id[j]=cnt++;}}
   assert(cnt==18);
   for(int j=0;j<20;j++)if(id[j]<0&&j!=y)id[j]=18;
   // Order the six rows by how soon they create testable triples.
   int seen=0;for(int j=0;j<20;j++)if(id[j]==18)seen|=1<<j;
   int slot=0;
   for(int d=0;d<6;d++){
     int best=-1,sel=0;
     for(int m:V[t].Q)if(m>>y&1){
       int g=m^(1<<y);if(g&seen)continue;
       int val=0;
       for(int a:V[t].Q)if((a&g)&&!(a>>y&1)){int k=pc(a&seen);val+=k*(k-1)*100+k;}
       if(val>best)best=val,sel=g;
     }
     assert(pc(sel)==3);EACH(j,sel)id[j]=slot++;seen|=sel;
   }
   for(int j=0;j<20;j++)if(j!=y)lab[id[j]]=j;
   assert(lab[18]==(int)low(((1<<20)-1)^((1<<y)|(seen^(1<<lab[18])))));
   for(I m:V[t].Q)if(!(m>>y&1)){
     int j=0;EACH(i,m)quads[n][j++]=id[i];
     auto b=quads[n++];for(int&i:b)if(i==18)i=-1;
     sort(b.begin(),b.end());
     for(int k=0;k<4;k++){
       int z[3],pos=0;for(int l=0;l<4;l++)if(l!=k)z[pos++]=b[l];
       if(z[0]<0)z[0]=18;
       assert(z[1]/3<z[2]/3);group[z[2]/3].push_back({z[0],z[1],z[2]%3});
     }
   }
   assert(n==23||n==24);
 }
};
vector<Root> T;
struct Hit{
 array<I,30> b{};
 array<I,6> key(int y)const{
   array<I,6> v={};int n=0;for(auto m:b)if(m>>y&1){assert(n<6);v[n++]=m;}return v;
 }
 bool ok(const Hit& h)const{for(I m:b)for(I l:h.b)if(l!=m&&pc(l&m)>2)return false;return true;}
};
int pm[36][3];
struct Gen{
 const Root &L;int a[19];U banned[19][19][3]={};U raw=0;
 Hit base;vector<Hit>& H;
 Gen(const Root&x,vector<Hit>&out):L(x),H(out){
   int n=0;for(int b:V[x.typ].Q)if(b>>x.r&1)base.b[n++]=b|X;
   assert(n==6);
   for(int e=0;e<L.n;e++){auto b=L.quads[e];
   for(int i:b)for(int j:b)if(j!=i)for(int k:b)if(k!=j&&k!=i&&k<18){
     for(int s=0;s<36;s++)for(int l=0;l<3;l++)if(pm[s][l]==k)banned[i][j][l]|=1ULL<<s;
   }}
   a[18]=18;
 }
 void add(const Root&R){
   ++raw;
   I bits[19];for(int i=0;i<19;i++)bits[i]=1<<L.lab[a[i]];
   Hit q=base;for(int j=0;j<R.n;j++){auto b=R.quads[j];q.b[j+6]=(1<<L.r)|bits[b[0]]|bits[b[1]]|bits[b[2]]|bits[b[3]];}
   sort(q.b.begin(),q.b.end());H.push_back(q);
 }
 template<int d>void rec(const Root&R,U left){
   U bad=0;
   for(auto h:R.group[d])bad|=banned[a[h.a]][a[h.b]][h.l];
   for(U q=left&~bad;q;q&=q-1){
      int e=__builtin_ctzll(q);copy(pm[e],pm[e]+3,a+3*d);
      if constexpr (d==5)add(R);else rec<d+1>(R,left&~(63ULL<<(e/6*6)));
   }
 }
 void run(){for(auto& R:T)if(R.typ>=5)rec<0>(R,(1ULL<<36)-1);}
};
void readlinks(){
 int s=0;for(int g=0;g<6;g++){
   int a[3]={3*g,3*g+1,3*g+2};
   do{copy(a,a+3,pm[s++]);}while(next_permutation(a,a+3));
 }
 string ln;while(getline(cin,ln)){
   istringstream f(ln);Type t;I b;
   while(f>>b){assert(pc(b)==4&&b<X);for(auto m:t.Q)assert(pc(m&b)<=1);t.Q.push_back(b);}
   assert(t.Q.size()==(V.size()<5?30:29));
   for(int i=0;i<20;i++){int n=0;for(int b:t.Q)n+=b>>i&1;if(n==6)t.high.push_back(i);}
   assert(t.high.size()>=16);V.push_back(t);
 }
 for(int t=0;t<(int)V.size();t++)for(int v:V[t].high)T.emplace_back(t,v);
 cerr<<V.size()<<" types "<<T.size()<<" roots\n";
}
struct Weak{
 const int t,r;int d=0;int img[20]={},cur[20]={},ext[20],n=0;
 int ga[5][3],gb[5][3];bool forbidden[1<<20]={};
 vector<Hit>&H;Hit h{};int count=0;
 int rem[20];vector<int> groups[20];int Q[29],ord=0;
 Weak(int tt,int rr,vector<Hit>&out):t(tt),r(rr),H(out){
   for(int b:V[t].Q){
      if(b>>r&1){
        h.b[d+1]=b|(1<<20);int k=0;
        for(int p=b^(1<<r);p;p&=p-1)ga[d][k++]=p&-p;
        d++;
      }else for(int p=b;p;p&=p-1)forbidden[b^(p&-p)]=true;
   }
   assert(d==4||d==5);
   int present=1<<r;for(int g=0;g<d;g++)for(int j=0;j<3;j++)present|=ga[g][j];
   for(int p=((1<<20)-1)^present;p;p&=p-1)ext[n++]=p&-p;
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
        h.b[i+d+1]=w;
     }
     Hit g=h;sort(g.b.begin(),g.b.end());H.push_back(g);count++;return;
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
   for(int s=5;s<71;s++)for(int v=0;v<20;v++){
     int g=0;for(int m:V[s].Q)g+=m>>v&1;
     if(g!=d)continue;
     int mask=(1<<v),pos=0;
     for(int m:V[s].Q)if(m>>v&1){
       int j=0;for(int p=m^(1<<v);p;p&=p-1){int z=__builtin_ctz(p);gb[pos][j++]=z;cur[z]=n+pos;}
       pos++;mask|=m;
     }
     int end=0;
     for(int p=((1<<20)-1)^mask;p;p&=p-1){int z=__builtin_ctz(p);cur[z]=end;rem[end++]=z;}
     assert(end==n);for(auto&c:groups)c.clear();
     ord=0;
     for(int m:V[s].Q)if(!(m>>v&1)){
        Q[ord++]=m;
        for(int p=m;p;p&=p-1){
          int b=m^(p&-p),dep=0;
          for(int q=b;q;q&=q-1)dep=max(dep,cur[__builtin_ctz(q)]);
          groups[dep].push_back(b);
        }
     }
     assert(ord==29-d);extra(0,(1<<n)-1);
   }
 }
};


}

int main(int argc,char**argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);init();read_data();mode=1;
 Catalogue::readlinks();
 for(int t=atoi(argv[1]);t<atoi(argv[2]);t+=atoi(argv[3]))for(int y=0;y<20;y++){
   bool sel=true;for(auto&p:G[t])if(p[y]<y)sel=false;if(!sel||y!=atoi(argv[6]))continue;
   int d=0;for(int u:blocks[t])d+=u>>y&1;
   if(d>atoi(argv[4])||d<atoi(argv[5]))continue;
   vector<Catalogue::Hit> H;
   if(d==6){
     Catalogue::Root r(t,y);Catalogue::Gen gen(r,H);gen.run();
   }else{Catalogue::Weak w(t,y,H);w.run();}
   sort(H.begin(),H.end(),[](auto&a,auto&b){return a.b<b.b;});
   H.erase(unique(H.begin(),H.end(),[](auto&a,auto&b){return a.b==b.b;}),H.end());
   stringstream f;
   for(auto&h:H){for(auto b:h.b)f<<b<<" ";f<<"\n";}
   solve(t,y,f,(y<9?16000:65000));
 }
}
