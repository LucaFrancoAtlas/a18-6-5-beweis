#include<bits/stdc++.h>
using namespace std;
using m=uint32_t;using U=uint64_t;
using Core=array<m,74>;
using Mask=bitset<128>;
int pc(int w){return __builtin_popcount(w);}
int low(int w){return __builtin_ctz(w);}
constexpr int W=(8568+63)/64;
using Ban=array<U,W>;
vector<Ban> B;vector<int> A;
int id[1<<18];
void init(){
 for(int m=0;m<1<<18;m++)if(pc(m)==5)A.push_back(m);
 assert(A.size()==8568);
 for(int u=0;u<1<<18;u++)if(3<=pc(u)&&pc(u)<=4){
   id[u]=B.size();Ban row={};
   for(int j=0;j<int(A.size());j++)if(pc(u&A[j])>=3)row[j/64]|=1ull<<(j%64);
   B.push_back(row);
 }
}
Mask adj[128];int best;long long calls;
void extend(Mask pool,int taken){
  best=max(best,taken);calls++;
  int order[128],color[128],n=0,c=0;
  for(Mask h=pool;h.any();){
    c++;
    for(Mask w=h;w.any();){
      int a=w._Find_first();order[n]=a;color[n++]=c;
      h.reset(a);w.reset(a);w&=~adj[a];
    }
  }
  while(n){
    --n;if(taken+color[n]<=best)return;
    int a=order[n];pool.reset(a);extend(pool&adj[a],taken+1);
  }
}
int main(int argc,char**argv){
 assert(argc==2);init();
 ifstream f(argv[1],ios::binary);assert(f);Core row;int n=0;
 map<pair<int,int>,int> counts;int top=0,other=0;
 while(f.read((char*)row.data(),sizeof(row))){
    int y=row[1],z=row[2],d[21]={},label[21]={};int size=0;
    for(int i=0;i<20;i++)if(i!=y&&i!=z)label[i]=1<<size++;
    assert(size==18);Ban ban={};int pairs[21][21]={};
    for(int j=4;j<74;j++)if(row[j]){
       int p=row[j],q=0;assert(pc(p)==5&&p<(1<<21));
       for(int s=p;s;s&=s-1){
         int i=low(s);q|=label[i];d[i]++;
         for(int u=s&(s-1);u;u&=u-1){
            auto& seen=pairs[i][low(u)];assert(!(seen&p));seen|=p^(1<<i)^(1<<low(u));
         }
       }
       assert(pc(q)==3||pc(q)==4);auto&r=B[id[q]];
       for(int i=0;i<W;i++)ban[i]|=r[i];
    }
    assert(d[20]==29&&d[y]==29&&d[z]==28);
    vector<int> pool;int cnt[18]={};
    for(int j=0;j<W;j++)for(U bits=~ban[j];bits;bits&=bits-1){
       int i=j*64+__builtin_ctzll(bits);if(i>=8568)continue;
       pool.push_back(A[i]);for(int s=A[i];s;s&=s-1)cnt[low(s)]++;
    }
    vector<pair<int,int>> points;
    for(int i=0;i<20;i++)if(label[i])points.emplace_back(cnt[low(label[i])]+4*d[i],i);
    sort(points.begin(),points.end());bool done=false;
    for(auto [v,i]:points){
      vector<int> cand;for(int a:pool)if(a&label[i])cand.push_back(a);
      assert(cand.size()<=128);Mask all;
      for(int j=0;j<int(cand.size());j++){
        all.set(j);adj[j].reset();
        for(int k=0;k<j;k++)if(pc(cand[j]&cand[k])<=2){adj[k].set(j);adj[j].set(k);}
      }
      best=0;extend(all,0);if(d[i]+best<28){
        ++counts[{int(row[0]),d[i]+best}];top=max(top,d[i]+best);done=true;break;
      }
      other++;
    }
    assert(done);n++;
 }
 assert(n==123026&&f.eof()&&!f.gcount());
 cout<<"cores "<<n<<" extra_points_tried "<<other<<" largest_rejection "<<top<<" calls "<<calls<<'\n';
 for(auto [k,v]:counts)cout<<k.first<<' '<<k.second<<' '<<v<<'\n';
}
