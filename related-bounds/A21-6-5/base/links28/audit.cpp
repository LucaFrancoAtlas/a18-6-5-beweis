#include<bits/stdc++.h>
using namespace std;
using P=array<int,20>;using B=array<int,28>;
P readP(istream& f){P p;int full=0;for(int &v:p){f>>v;assert(f&&0<=v&&v<20);full|=1<<v;}assert(full==(1<<20)-1);return p;}
B mapped(B b,P p){
 B r={};for(int i=0;i<28;i++)for(int x=b[i];x;x&=x-1)r[i]|=1<<p[__builtin_ctz(x)];
 sort(r.begin(),r.end());return r;
}
int main(int argc,char**argv){
 vector<B> A;set<B> seen;map<pair<int,int>,int> dist;
 ifstream R("reps.txt"),M("maps.txt"),T("aut.txt");B b;
 while(R>>b[0]){
   for(int i=1;i<28;i++){R>>b[i];assert(R);}
   assert(is_sorted(b.begin(),b.end())&&seen.insert(b).second);
   int F=0;int used[20]={};
   for(int q:b){
     assert(q>0&&q<1<<20&&__builtin_popcount(q)==4);
     for(int s=q;s;s&=s-1){int v=__builtin_ctz(s);assert(!(used[v]&q));used[v]|=q^(1<<v);}
   }
   for(int j=0;j<20;j++)if(__builtin_popcount(used[j])==18)F|=1<<j;
   int count=0;
   for(int i=0;i<20;i++)if(F>>i&1)count+=__builtin_popcount(F&~(used[i]|(1<<i)));
   assert((argc==1?count>0:count==0)&&count%2==0);dist[{20-__builtin_popcount(F),count/2}]++;
   A.push_back(b);
 }
 vector<int> reps(A.size()),aut(A.size());int n=0,id,orders=0;
 while(T>>id){
   P p=readP(T);
   assert(id>=0&&id<int(A.size())&&mapped(A[id],p)==A[id]);aut[id]++;orders++;
 }
 while(cin>>b[0]){
   for(int i=1;i<28;i++){cin>>b[i];assert(cin);}
   M>>id;assert(M&&id>=0&&id<int(A.size()));P p=readP(M);assert(mapped(b,p)==A[id]);reps[id]++;n++;
 }
 assert(!(M>>id));for(int i=0;i<int(A.size());i++)assert(reps[i]&&aut[i]);
 cerr<<"Checked "<<n<<" raw records, "<<A.size()<<" representatives, "<<orders<<" automorphisms\n";
 for(auto [k,v]:dist)cout<<k.first<<" "<<k.second<<" "<<v<<"\n";
}
