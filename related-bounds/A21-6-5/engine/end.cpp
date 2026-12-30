#include "common.h"
constexpr int K=36;
using Mask=array<U,K>;
Mask ban[3877],all;
m choices[K*64];int candidates;
void setup(){
 for(m b=1;b<=mask;b++)if(pc(b)==5){
   bool ok=true;for(m a:X)if(pc(a&b)>2){ok=false;break;}if(!ok)continue;
   assert(candidates<K*64);choices[candidates]=b;
   all[candidates/64]|=1ULL<<(candidates%64);
   for(m q=b;q;q=(q-1)&b)if(pc(q)==3)ban[rank0[q]][candidates/64]|=1ULL<<(candidates%64);
   candidates++;
 }
 for(int i=firstq;i<nsubset;i++){
    m b=subsets[i];EACH(j,b)for(int k=0;k<K;k++)ban[i][k]|=ban[rank0[b^(1<<j)]][k];
 }
}
long long progress[7],method[7][3],total[7],rest[7],verified=0;int peak[7],largest[7],smallest[7]={0,0,0,0,10000,10000,10000};
void control(const Row&a,const Row&b,vector<m>&V,int d){
 vector<m> F;for(m x:X)F.push_back(x|(1u<<20));
 for(int i=0;i<22;i++){
    F.push_back(subsets[a[i]]|(i<d?3<<18:1<<19));if(i>=d)F.push_back(subsets[b[i]]|(1<<18));
 }
 int deg[21]={};
 for(int i=0;i<(int)F.size();i++){
    m q=F[i];assert(pc(q)==5);for(int j=0;j<i;j++)assert(pc(q&F[j])<=2);
    EACH(v,q)deg[v]++;
 }
 assert(deg[18]==28&&deg[19]==28&&deg[20]==30);
 vector<m> valid;for(m q=1;q<=mask;q++)if(pc(q)==5){
    bool ok=true;for(m a:F)if(pc(a&q)>2){ok=false;break;}
    if(ok)valid.push_back(q);
 }
 assert(valid==V);verified++;
}
bool blocked(vector<m>&V,int need){
 m sets[28][128];int sz[28]={};int k=0;
 for(m q:V){
    int i=0;
    for(;i<k;i++){
      int j=0;for(;j<sz[i];j++)if(pc(q&sets[i][j])<3)break;
      if(j==sz[i])break;
    }
    if(i==k&&++k>=need)return false;
    assert(sz[i]<128);sets[i][sz[i]++]=q;
 }
 return k<need;
}
void solve(const Row&a,const Row&b){
 assert(getkey(a)==getkey(b));int d=0;while(d<22&&a[d]<firstq)d++;
 assert(d>=4&&d<=6);
 int deg[18];fill(deg,deg+18,6);
 Mask forbid{};
 for(int u=0;u<2;u++){
   const auto&row=u==0?a:b;
   for(int i=(u?d:0);i<22;i++){
     m q=subsets[row[i]];EACH(j,q)deg[j]++;
     for(int k=0;k<K;k++)forbid[k]|=ban[row[i]][k];
   }
 }
 vector<m> V;V.reserve(350);int freq[18]={};
 for(int k=0;k<K;k++)for(U s=all[k]&~forbid[k];s;s&=s-1){
   m b=choices[64*k+__builtin_ctzll(s)];V.push_back(b);EACH(v,b)freq[v]++;
 }
 if(progress[d]<4||progress[d]%8192==0)control(a,b,V,d);
 progress[d]++;total[d]+=V.size();largest[d]=max(largest[d],(int)V.size());smallest[d]=min(smallest[d],(int)V.size());
 pair<int,int> order[18];
 for(int i=0;i<18;i++)order[i]={freq[i]+3*deg[i],i};
 sort(order,order+18);
 vector<m> S;S.reserve(80);
 int checked=0;
 for(auto [q,i]:order){
   checked++;int need=28-deg[i];if(need<=0)continue;
   if(freq[i]<need){method[d][0]++;break;}
   S.clear();for(m b:V)if((b>>i)&1)S.push_back(b);
   if(blocked(S,need)){method[d][1]++;break;}
   reverse(S.begin(),S.end());if(blocked(S,need)){method[d][2]++;break;}
   if(checked==18){
     rest[d]++;cout<<"open "<<d;for(auto&r:{a,b})for(auto v:r)cout<<" "<<v;cout<<endl;
   }
 }
 peak[d]=max(peak[d],checked);
}
int main(int argc,char**argv){
 assert(argc==3);readcase(argv[1]);setup();
 ifstream f(argv[2],ios::binary);assert(f.good());Row a,b;
 while(f.read((char*)&a,sizeof(Row))){f.read((char*)&b,sizeof(Row));assert(f);solve(a,b);}
 assert(f.eof()&&!f.gcount());
 for(int d=4;d<=6;d++){
   assert(progress[d]==rest[d]+accumulate(method[d],method[d]+3,0LL));
   cout<<t<<" "<<d<<" "<<candidates<<" "<<progress[d]<<" "<<(progress[d]?smallest[d]:0)<<" "<<largest[d]<<" "<<total[d]<<" "<<peak[d];
   for(auto n:method[d])cout<<" "<<n;
   cout<<" "<<rest[d]<<endl;
 }
 cerr<<"direct "<<verified<<" cpu "<<clock()/double(CLOCKS_PER_SEC)<<endl;
}
