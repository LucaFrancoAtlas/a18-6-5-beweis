#include<bits/stdc++.h>
using namespace std;
using U=uint64_t;
using List=array<uint16_t,18>;
int pop(int m){return __builtin_popcount(m);}
int low(int m){return __builtin_ctz(m);}
constexpr int fact[]={1,1,2,6,24,120,720};
struct Grid{
 U code; int a,b;long long roles,sym,raw,unique_lists;
 int mask[6]={},row[6]={},col[6]={};
 long long found=0,stabilizer=0,mass=0;
};
map<U,Grid> grids;
unordered_map<U,U>lookup;
int decode4[3061];
U fingerprint(int a,int b,array<int,6> r){
 sort(r.begin(),r.begin()+a);
 U k=8*a+b;for(int u:r)k=(k<<6)+u;return k;
}
void prepare(Grid&g){
 int a=g.a,b=g.b;
 assert(((g.code>>43)&7)==a&&((g.code>>40)&7)==b);
 int ci[6]={},ri[6]={},total=0;
 for(int j=0;j<b;j++){
    int m=g.mask[j]=(g.code>>(6*(b-1-j)))&63;
    assert(m<(1<<a)&&pop(m)<=3);ci[j]=pop(m);total+=pop(m);
    for(int i=0;i<a;i++)if(m>>i&1)ri[i]++;
 }
 int unused=18-3*a-3*b+total;
 assert(unused>=0&&unused<=3);
 int inside=fact[unused],next=0;
 for(int i=0;i<a;i++){
    assert(ri[i]<=3);
    for(int j=0;j<b;j++)if(g.mask[j]>>i&1){
       int bit=1<<next++;g.row[i]|=bit;g.col[j]|=bit;
    }
    inside*=fact[3-ri[i]];
    for(int u=ri[i];u<3;u++)g.row[i]|=1<<next++;
 }
 for(int j=0;j<b;j++){
    inside*=fact[3-ci[j]];
    for(int u=ci[j];u<3;u++)g.col[j]|=1<<next++;
 }
 assert(next+unused==18);
 int p[6]={0,1,2,3,4,5};
 U start=0;long long permutations=0;
 do{
   array<int,6>r={};
   for(int j=0;j<b;j++)for(int i=0;i<a;i++)if(g.mask[j]>>i&1)r[i]|=1<<p[j];
   U key=fingerprint(a,b,r);
   auto [q,ok]=lookup.emplace(key,g.code);assert(ok||q->second==g.code);
   if(!start)start=key;
   if(start==key){
      int seen[64]={},rep=1;
      for(int i=0;i<a;i++)rep*=++seen[r[i]];
      permutations+=rep;
   }
 }while(next_permutation(p,p+b));
 g.stabilizer=inside*permutations;
 assert(g.stabilizer==g.sym);
}
void inventory(const string&root,long long&scale){
 auto path=root+"/links28/";
 ifstream A(path+"aut.txt"),R(path+"reps.txt");
 assert(A&&R);
 vector<long long>order(91167);
 int t;while(A>>t){
   order.at(t)++;
   int seen=0,u;for(int j=0;j<20;j++){A>>u;assert(A&&0<=u&&u<20);seen|=1<<u;}
   assert(seen==(1<<20)-1);
 }
 scale=1;for(auto u:order){assert(u>0);scale=lcm(scale,u);}assert(scale<=1000000);
 for(t=0;t<int(order.size());t++){
   int c[20]={},d[20]={},star[20][6];
   for(int j=0;j<28;j++){
     int m;R>>m;assert(R&&m>0&&m<(1<<20)&&pop(m)==4);
     for(int s=m;s;s&=s-1){
       int i=low(s);assert(!(c[i]&m)&&d[i]<6);
       star[i][d[i]++]=m^(1<<i);c[i]|=m^(1<<i);
     }
   }
   if(*min_element(d,d+20)<4)continue;
   for(int y=0;y<20;y++)if(d[y]>=5){
     int col[20]={};
     for(int j=0;j<d[y];j++)for(int s=star[y][j];s;s&=s-1)col[low(s)]=1<<j;
     for(int x=0;x<20;x++)if(x!=y&&d[x]>=d[y]&&!(c[x]>>y&1)){
       array<int,6>r={};
       for(int i=0;i<d[x];i++)for(int s=star[x][i];s;s&=s-1)r[i]|=col[low(s)];
       U key=lookup.at(fingerprint(d[x],d[y],r));auto&g=grids.at(key);
       g.found++;g.mass+=scale/order[t];
     }
   }
 }
 int extra;assert(!(R>>extra));
}
void checkdb(const Grid&g,const string&dir){
 int base[18]={},degrees[18]={};
 auto insert=[](int u,int*adj,int*deg){
   for(int s=u;s;s&=s-1){
      int i=low(s);assert(!(adj[i]&u));adj[i]|=u^(1<<i);deg[i]++;
   }
 };
 for(int i=0;i<g.a;i++)insert(g.row[i],base,degrees);
 for(int j=0;j<g.b;j++)insert(g.col[j],base,degrees);
 int length=28-g.a-g.b;
 ifstream f(dir+"/"+to_string(g.code),ios::binary);
 assert(f);
 List prev={},now;
 long long count=0;
 while(f.read((char*)now.data(),sizeof(now))){
    assert(prev<now);
    int adj[18],deg[18];copy(base,base+18,adj);copy(degrees,degrees+18,deg);
    int v=0;
    for(int i=0;i<length;i++){
       int u=now[i];assert(v<u&&u<=3060);v=u;
       insert(decode4[u],adj,deg);
    }
    for(int i=length;i<18;i++)assert(now[i]==0);
    for(int j=0;j<18;j++)assert(4<=deg[j]&&deg[j]<=6);
    prev=now;count++;
 }
 assert(f.eof()&&!f.gcount()&&count==g.unique_lists);
}
int main(int argc,char**argv){
 assert(argc==3||argc==4);ios::sync_with_stdio(false);
 int n=0;for(int m=0;m<1<<18;m++)if(pop(m)==4)decode4[++n]=m;
 assert(n==3060);
 ifstream f(argv[2]);assert(f);
 for(int i=0;i<168;i++){
    Grid g;f>>g.code>>g.a>>g.b>>g.roles>>g.sym>>g.raw>>g.unique_lists;
    assert(f&&5<=g.b&&g.b<=g.a&&g.a<=6);
    prepare(g);assert(grids.emplace(g.code,g).second);
 }
 int extra;assert(!(f>>extra));
 long long scale=0;inventory(argv[1],scale);
 long long roles=0,total=0;
 cout<<"key a b stabilizer roles mass_numerator denominator predicted recorded\n";
 for(auto&[key,g]:grids){
    assert(g.found==g.roles&&g.found*g.stabilizer==g.raw);
    assert(g.mass*g.stabilizer==g.unique_lists*scale);
    cout<<key<<' '<<g.a<<' '<<g.b<<' '<<g.stabilizer<<' '<<g.found<<' '<<g.mass<<' '<<scale<<' '<<g.mass*g.stabilizer/scale<<' '<<g.unique_lists<<'\n';
    roles+=g.found;total+=g.unique_lists;
    if(argc==4)checkdb(g,argv[3]);
 }
 cerr<<"grids "<<grids.size()<<" roles "<<roles<<" lists "<<total<<" binary_checked "<<(argc==4?total:0)<<endl;
}
