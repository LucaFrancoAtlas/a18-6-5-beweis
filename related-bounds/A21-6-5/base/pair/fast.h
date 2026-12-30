#include <immintrin.h>
#include <bits/stdc++.h>
using namespace std;
using m=unsigned;using U=uint64_t;
inline int pc(m x){return __builtin_popcount(x);}
constexpr int K=8, S=97;
long long nodes=0,cutoff;
struct Mask{
 U w[S]{};
 void set(int j){w[j>>6]|=1ULL<<(j&63);}
 void join(const Mask &b){for(int k=0;k<S;k++)w[k]|=b.w[k];}
};
int idx[1<<17];Mask mb[5000],unit[17];
vector<m>Z;
void initfilter(){
 int n=0;
 for(m q=0;q<1<<17;q++){
   if(pc(q)==3||pc(q)==4)idx[q]=++n;
   if(pc(q)==5){
      for(m p=q;p;p=(p-1)&q)if(pc(p)==3||pc(p)==4)mb[idx[p]].set(Z.size());
      for(int p=q;p;p&=p-1)unit[__builtin_ctz(p)].set(Z.size());
      Z.push_back(q);
   }
 }
 assert(Z.size()==6188);
}
#include "solver.h"
#include "tiny.h"
struct Pair{
 int n=0,D[17]={};m fixed[60];Mask ban;
 void add(m q){assert(pc(q)==3||pc(q)==4);fixed[n++]=q;for(m v=q;v;v&=v-1)D[__builtin_ctz(v)]++;
    if(pc(q)==3)ban.join(mb[idx[q]]);
    else for(m r=q;r;r&=r-1)ban.join(mb[idx[q^(r&-r)]]);
 }
 int count(int w){int n=0;for(int k=0;k<S;k++)n+=__builtin_popcountll(unit[w].w[k]&~ban.w[k]);return n;}
 int test(int w,int target){
   m C[512];int n=0;
   for(int k=0;k<S;k++)for(U s=unit[w].w[k]&~ban.w[k];s;s&=s-1){assert(n<512);C[n++]=Z[64*k+__builtin_ctzll(s)];}
   Filter v;for(int i=0;i<n;i++)C[i]^=1u<<w;
   if(n<=128){Fast128 f;return f.solve(C,n,target-D[w],mode);}return v.solve(C,n,target-D[w],mode);
 }
};
