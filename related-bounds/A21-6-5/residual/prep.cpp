#include <bits/stdc++.h>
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
 void run(){for(auto& R:T)if(R.typ>=L.typ && R.typ!=29)rec<0>(R,(1ULL<<36)-1);}
};
void read(){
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

void extract(int t,int y,ofstream&out){
    vector<Hit> H;Root l(t,y);Gen g(l,H);g.run();
    sort(H.begin(),H.end(),[](auto&h,auto&k){return h.b<k.b;});
    H.erase(unique(H.begin(),H.end(),[](auto&h,auto&k){return h.b==k.b;}),H.end());
    int z=l.lab[18];assert(y!=z);unsigned n[2][2]={};
    for(auto&h:H){
       int d=0,e=0;for(auto q:V[t].Q)d+=q>>z&1;for(auto b:h.b)e+=b>>z&1;
       assert(d>=5&&d<=6&&e>=5&&e<=6);
       n[d-5][e-5]++;
       array<I,52> f{};int pos=0;
       for(I b:V[t].Q)f[pos++]=b|X;
       for(I b:h.b)if(b&&!(b&X))f[pos++]=b;
       assert(pos==52);I v[]={I(t),I(y),I(z)};
       out.write((char*)v,12);out.write((char*)f.data(),52*4);
    }
    cout<<t<<" "<<y<<" "<<z<<" "<<g.raw<<" "<<H.size();
    for(auto&r:n)for(auto v:r)cout<<" "<<v;cout<<endl;
}
int main(int argc,char**argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);read();assert(V.size()==71);
    for(int t=atoi(argv[1]);t<atoi(argv[2]);t+=atoi(argv[3]))if(t!=29){
       ofstream out("r"+to_string(t),ios::binary);
       for(int y:V[t].high)extract(t,y,out);
       out.close();assert(out);
    }
}
