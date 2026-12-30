#include<bits/stdc++.h>
using namespace std;
using U=uint64_t;
using M=uint32_t;
using P=array<M,18>;
int pc(M v){return __builtin_popcount(v);}
int low(M v){return __builtin_ctz(v);}
M table[3877];
struct Query{M t,y,z,index;array<uint16_t,42> q;};
struct Record{M t,y,z;array<M,52> f;};
static_assert(sizeof(Record)==220&&sizeof(Query)==100);
struct Form{
 int a,b;array<M,6> x{},y{};
 Form(U key){
   a=(key>>43)&7;b=(key>>40)&7;
   int n=0;
   for(int i=0;i<a;i++){
      for(int j=0;j<b;j++)if(key>>(6*(b-1-j)+i)&1){
        x[i]|=1<<n;y[j]|=1<<n;n++;
      }
      while(pc(x[i])<3)x[i]|=1<<n++;
   }
   for(int j=0;j<b;j++)while(pc(y[j])<3)y[j]|=1<<n++;
   assert(n<=18);sort(x.begin(),x.end());sort(y.begin(),y.end());
 }
};
array<M,29> links[71];int ban[1<<20];
struct Role{
 int t,y,z,n,raw,counts[4],actual[4]={},nonz=0;
 M sig[20]={};
 void initialize(){
    assert(y!=z&&t!=29&&5<=t&&t<=70);
    int rest=(1<<20)-1-(1<<y);
    for(M b:links[t]){
       if(b>>y&1)rest&=~b;
       if(!(b>>z&1)){
          for(M u=b&~(1<<y);u;u&=u-1)sig[low(u)]|=1u<<nonz;
          ++nonz;
       }
    }
    assert(rest==M(1<<z)&&23<=nonz&&nonz<=24);
    for(int i=0;i<20;i++)if(i!=y&&i!=z){
       assert(pc(sig[i])>=4);for(int j=0;j<i;j++)assert(sig[i]!=sig[j]);
    }
 }
 void source(const Record&r){
    assert(t==r.t&&y==r.y&&z==r.z);M seen[20]={};
    int a=0,b=0;
    for(int j=0;j<52;j++){
       M u=r.f[j];assert(pc(u)==5&&u<(1<<21));
       if(j<29){assert(u==(links[t][j]|(1u<<20)));a+=u>>z&1;}
       else{
          assert(u<(1<<20)&&(u>>y&1));b+=u>>z&1;
          assert(ban[u^(1<<y)]!=t);
       }
       if(u>>y&1){
          M v=u^(1<<y);v&=(1<<20)-1;
          for(M s=v;s;s&=s-1){
             int i=low(s);assert(!(seen[i]&v));seen[i]|=v^(1<<i);
          }
       }
    }
    assert(5<=a&&a<=6&&5<=b&&b<=6);actual[2*(a-5)+b-5]++;
 }
 void route(const Query&q,const Record&r,const Form&g){
    assert(q.t==t&&q.y==y&&q.z==z&&r.t==t&&r.y==y&&r.z==z);
    P s={};M f[20]={};
    for(int j=0;j<nonz;j++){
       assert(1<=q.q[j]&&q.q[j]<=3876);
       for(M u=table[q.q[j]];u;u&=u-1)s[low(u)]|=1u<<j;
    }
    M all=0;
    for(int j=0;j<18;j++){
       int i=0;while(i<20&&sig[i]!=s[j])++i;
       assert(i<20&&s[j]&&!f[i]);f[i]=1<<j;all|=1<<i;
    }
    assert(all==((1<<20)-1-(1<<y)-(1<<z)));
    int k=0,a=0,b=0;array<M,6>X{},Y{};
    for(int j=0;j<52;j++){
       M u=r.f[j],v=0;
       for(M w=u&all;w;w&=w-1)v|=f[low(w)];
       if(u>>z&1){
         if(j<29){assert(a<6);X[a++]=v;}else{assert(b<6);Y[b++]=v;}
       }else{
         assert(k<42&&q.q[k]<=3876&&table[q.q[k]]==v);++k;
       }
    }
    for(;k<42;k++)assert(!q.q[k]);
    if(a<b)swap(X,Y);
    sort(X.begin(),X.end());sort(Y.begin(),Y.end());assert(X==g.x&&Y==g.y);
 }
};
int main(int argc,char**argv){
 assert(argc==3);
 string dir=argv[2];
 int idx=0;for(int e:{3,4})for(M m=1;m<(1<<18);m++)if(pc(m)==e)table[++idx]=m;
 assert(idx==3876);
 ifstream lf(string(argv[1])+"/near21/all/reps.txt");
 for(int t=5;t<=70;t++)for(M&b:links[t]){lf>>b;assert(lf);}
 Role roles[71][20]={};int N[71]={};
 ifstream prep(dir+"/prep.txt");
 for(int j=0;j<1040;j++){
   Role r{};prep>>r.t>>r.y>>r.z>>r.raw>>r.n;
   for(int&n:r.counts)prep>>n;assert(prep);
   r.initialize();assert(roles[r.t][r.y].nonz==0);roles[r.t][r.y]=r;N[r.t]+=r.n;
 }
 int total=0;
 for(int t=5;t<=70;t++)if(t!=29){
   for(int i=0;i<20;i++){
     int d=0;for(M u:links[t])d+=u>>i&1;
     assert((d==6)==(roles[t][i].nonz>0));
   }
 }
 map<pair<U,int>,int> counts;ifstream route(dir+"/route.txt");
 for(int j=0;j<1008;j++){
    U key;int part,count;route>>key>>part>>count;assert(route);
    assert(counts.emplace(make_pair(key,part),count).second);
 }
 for(int part=5;part<=10;part++){
    vector<Record>R[71];vector<char>seen[71];
    for(int t=part;t<=70;t+=6)if(t!=29){
       ifstream f(dir+"/r"+to_string(t),ios::binary);
       R[t].resize(N[t]);seen[t].resize(N[t]);
       f.read((char*)R[t].data(),sizeof(Record)*N[t]);assert(f&&f.peek()==EOF);
       for(M u:links[t])for(M v=u;v;v&=v-1){
          M h=u^(v&-v);for(int i=0;i<20;i++)ban[h|(1<<i)]=t;
       }
       int last=-1;array<M,52>prev{};
       for(auto&r:R[t]){
          assert(r.t==t&&r.y<20);
          assert(int(r.y)>last||(last==int(r.y)&&prev<r.f));
          last=r.y;prev=r.f;
          roles[t][r.y].source(r);
       }
       for(auto&r:roles[t])if(r.n)for(int j=0;j<4;j++){if(r.counts[j]!=r.actual[j])cerr<<r.t<<" "<<r.y<<" "<<r.z<<" "<<r.counts[j]<<" "<<r.actual[j]<<endl;assert(r.counts[j]==r.actual[j]);}
    }
    int tested=0;
    for(auto&[p,c]:counts)if(p.second==part){
       U key=p.first;Form form(key);
       ifstream f(dir+"/bucket/"+to_string(key)+"-"+to_string(part),ios::binary);
       for(int j=0;j<c;j++){
          Query q;f.read((char*)&q,sizeof(q));assert(f);
          assert(q.t<=70&&q.y<20&&q.index<R[q.t].size());
          assert(!seen[q.t][q.index]++);
          roles[q.t][q.y].route(q,R[q.t][q.index],form);tested++;
       }
       assert(f.peek()==EOF);
    }
    for(auto&v:seen)for(char c:v)assert(c==1);
    cout<<"partition "<<part<<" records "<<tested<<endl;
    total+=tested;
 }
 cout<<"source rows validated and transported once "<<total<<endl;
}
