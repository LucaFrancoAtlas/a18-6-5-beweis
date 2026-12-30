#include <bits/stdc++.h>
using namespace std;
using U = unsigned long long;
struct Bits{
 U w[4]{};
 inline int first()const{for(int j=0;j<4;j++) if(w[j])return 64*j+__builtin_ctzll(w[j]);return -1;}
 inline void add(int j){w[j>>6]|=1ULL<<(j&63);}
 inline void erase(int j){w[j>>6]&=~(1ULL<<(j&63));}
 inline void both(const Bits &b){for(int j=0;j<4;j++)w[j]&=b.w[j];}
};
struct Search{
 int words[256],nb=0,base[10],id,n;
 int result[12]; Bits ok[256];
 U nodes=0,done=0;
 void dfs(Bits P,int d) {
   nodes++;
   // Greedy proper colouring, put aside up to d-1 independent sets.
   Bits rem=P;
   for(int i=1;i<d;i++){
     Bits S=rem;int v=S.first(); if(v<0)return;
     while(v>=0){rem.erase(v);S.erase(v);S.both(ok[v]);v=S.first();}
   }
   for(int v=rem.first();v>=0;v=rem.first()){
     rem.erase(v);P.erase(v);result[d-1]=words[v];
     if(d==1){done++;cout<<id;for(int x:result)cout<<' '<<x;cout<<'\n';}
     else {Bits Q=P;for(int j=0;j<4;j++)Q.w[j]&=~ok[v].w[j];dfs(Q,d-1);}
   }
 }
 bool next(){
   if(!(cin>>id>>n))return false;
   for(int&i:base)cin>>i;
   Bits P;
   for(int i=0;i<65536;i++)if(__builtin_popcount(i)==4){
      bool b=true;for(int m:base)if(__builtin_popcount(i&m)>1)b=false;
      if(b){assert(nb<256);words[nb]=i;P.add(nb++);}
   }
   for(int i=0;i<nb;i++)for(int j=0;j<nb;j++)if(__builtin_popcount(words[i]&words[j])>1)ok[i].add(j);
   dfs(P,12);cerr<<id<<" "<<n<<" candidates="<<nb<<" nodes="<<nodes<<" completions="<<done<<endl;
   return true;
 }
};
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);while(Search().next()){}
}
