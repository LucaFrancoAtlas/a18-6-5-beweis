#pragma once
#include <bits/stdc++.h>
using namespace std;
#define pc __builtin_popcount
// multicover by triples and 4-of-5 families; weights small
struct MC{
 vector<int>S,C;vector<vector<int>>mem,by;int nc,ns;mt19937 rng{1};
 vector<int>pos,lst;long long iters=0;
 void init(const vector<int>&S_){S=S_;ns=S.size();for(int z:{3,5})for(int t=0;t<65536;t++)if(pc(t)==z){vector<int>m;for(int j=0;j<ns;j++)if(pc(S[j]&t)>=(z==3?3:4))m.push_back(j);if(m.empty())continue;C.push_back(t);mem.push_back(m);}nc=C.size();by.resize(ns);for(int c=0;c<nc;c++)for(int j:mem[c])by[j].push_back(c);}
 // cover every pool element >=h with total <=lim
 bool solve(const vector<int>&pool,int h,int lim,int maxit,vector<pair<int,int>>&out,int maxw=3){
  vector<int>need(ns,0),wt(ns,0),cv(ns,0),gain(nc,0),w(nc,0),tabu(nc,0);vector<int>sl;
  for(int j:pool){wt[j]=1;need[j]=h;}int unc=0,tot=0; long long defc=0;
  for(int j:pool){for(int c:by[j])gain[c]+=1;unc++;}
  // gain[c]=weighted deficit reduction when adding one unit; loss computed on the fly
  auto add=[&](int c){if(w[c]++==0)sl.push_back(c);tot++;for(int j:mem[c])if(need[j]){cv[j]++;if(cv[j]==h){unc--;for(int d:by[j])gain[d]-=wt[j];}}};
  auto rem=[&](int c){if(--w[c]==0)sl.erase(find(sl.begin(),sl.end(),c));tot--;for(int j:mem[c])if(need[j]){if(cv[j]==h){unc++;for(int d:by[j])gain[d]+=wt[j];}cv[j]--;}};
  auto loss=[&](int c){int l=0;for(int j:mem[c])if(need[j]&&cv[j]<=h)l+=wt[j];return l;};
  vector<int>cand;{vector<char>u(nc,0);for(int j:pool)for(int c:by[j])if(!u[c])u[c]=1,cand.push_back(c);}
  while(unc&&tot<lim){int b=-1;for(int c:cand)if(w[c]<maxw&&(b<0||gain[c]>gain[b]))b=c;add(b);}
  for(int it=1;unc&&it<maxit;it++){iters++;
   int b=-1,bl=1<<30;for(int c:sl)if(tabu[c]<it){int l=loss(c);if(l<bl)bl=l,b=c;}if(b<0)b=sl[rng()%sl.size()];rem(b);tabu[b]=it+3;
   int j,k=0;do j=pool[rng()%pool.size()];while(cv[j]>=h);int a=-1;for(int c:by[j])if(w[c]<maxw&&tabu[c]<it&&(a<0||gain[c]>gain[a]))a=c;if(a<0)a=by[j][rng()%by[j].size()];if(w[a]<maxw){add(a);}
   if(unc)for(int q:pool)if(cv[q]<h){wt[q]++;for(int c:by[q])gain[c]++;}
   while(tot<lim&&unc){int b2=-1;for(int c:cand)if(w[c]<maxw&&(b2<0||gain[c]>gain[b2]))b2=c;add(b2);}
  }
  if(unc)return false;out.clear();for(int c:sl)out.push_back({c,w[c]});return true;}
};
