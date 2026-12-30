#include<bits/stdc++.h>
using namespace std;
using m=unsigned;using B=bitset<512>;
int pc(m b){return __builtin_popcount(b);}
long long visits=0;
struct Graph{
 B all,neigh[512];
 vector<m>C;
 explicit Graph(vector<m> q):C(move(q)){
   assert(C.size()<=512);
   for(size_t i=0;i<C.size();i++){all.set(i);for(size_t j=0;j<i;j++)if(pc(C[i]&C[j])<=2){neigh[i].set(j);neigh[j].set(i);}}
 }
 vector<m> picked;long long emitted=0;
 bool search(B P,int k,const function<bool(const vector<m>&)>&accept){
    ++visits;
    if(k==0){emitted++;return accept(picked);}
    if((int)P.count()<k)return false;
    int a[512],n=0;B L=P;
    for(int c=1;L.any();c++){
       B U=L;
       while(U.any()){
          int j=U._Find_first();if(c>=k)a[n++]=j;
          U.reset(j);L.reset(j);U&=~neigh[j];
       }
    }
    while(n){
       int j=a[--n];P.reset(j);
       picked.push_back(C[j]);
       if(search(P&neigh[j],k-1,accept))return true;
       picked.pop_back();
    }
    return false;
 }
};
vector<m> candidates;int N,goal,target;
bool fit(m b,const vector<m>&T){for(m a:T)if(pc(a&b)>2)return false;return true;}
bool test(vector<m>A,int x,int y,int t,int id){
 int d[21]={};
 for(int i=0;i<(int)A.size();++i){
    m b=A[i];assert(pc(b)==5&&b<(1u<<N)&&((b>>x&1)||(b>>y&1)));
    for(int j=0;j<i;++j)assert(pc(b&A[j])<=2);
    for(int k=0;k<N;k++)d[k]+=b>>k&1;
 }
 assert(d[x]==(N==19?22:(t<5?30:29)));
 assert(d[y]==(N==19?22:29)|| (N==21&&d[y]==30));
 m centers=(1<<x)|(1<<y);
 vector<m>P,local[21];
 for(m b:candidates)if(!(b&centers)&&fit(b,A)){
   P.push_back(b);for(int k=0;k<N;k++)if(b>>k&1)local[k].push_back(b);
 }
 vector<pair<int,int>> order;
 for(int k=0;k<N;k++)if(k!=x&&k!=y)order.emplace_back((int)local[k].size()+10*d[k],k);
 sort(order.begin(),order.end());
 int need=d[x]+d[y]+(N-2)*target-goal*5+1;
 assert(need>=1&&need<=3);
 cout<<t<<" "<<y<<" "<<id<<" "<<need;
 for(int h=0;h<need;h++){
   int u=order[h].second;
   Graph G(local[u]);
   long long before=visits;
   bool ok=G.search(G.all,target-d[u],[&](const vector<m>&more){
      int r[21];copy(d,d+N,r);
      for(m b:more)for(int v=0;v<N;v++)r[v]+=b>>v&1;
      assert(r[u]==target);
      vector<m> by[21];
      for(m a:P)if(!(a>>u&1)&&fit(a,more)){
        for(int v=0;v<N;v++)if(a>>v&1)by[v].push_back(a);
      }
      int low=0;
      for(auto [s,v]:order)if(v!=u){
         Graph H(by[v]);assert(target>=r[v]);
         if(!H.search(H.all,target-r[v],[](auto&){return true;}))low++;
         if(low>=need)return false;
      }
      return true;
   });
   cout<<" "<<u<<" "<<local[u].size()<<" "<<G.emitted<<" "<<visits-before;
   if(ok){cout<<" OPEN"<<endl;return false;}
 }
 cout<<" CLOSED"<<endl;return true;
}
int main(int argc,char**argv){
 assert(argc==2);N=atoi(argv[1]);assert(N==19||N==21);
 target=N==19?21:28;goal=N==19?80:118;
 ifstream R(N==19?"reps.txt":"pool21");int L=N==19?275:71;
 vector<vector<m>>Q(L);string s;
 for(auto&v:Q){getline(R,s);istringstream f(s);m b;while(f>>b)v.push_back(b|(1<<(N-1)));}
 for(m b=1;b<(1u<<N);b++)if(pc(b)==5)candidates.push_back(b);
 int rows=0,passed=0;
 while(getline(cin,s)){
   int t,y,id,flags;string key;istringstream f(s);
   if(N==19){f>>key;assert(key=="OPEN");}
   f>>t>>y>>id;if(N==19)f>>flags;
   assert(f&&t>=0&&t<L&&y>=0&&y<N-1);
   vector<m>A=Q[t];int h=0;
   for(int a=0;a<(N==19?22:30);a++){
      m b;f>>b;assert(f);
      if(!b){assert(N==21&&a==0);continue;}
      assert(b>>y&1);h++;
      if(b>>(N-1)&1)assert(find(A.begin(),A.end(),b)!=A.end());
      else A.push_back(b);
   }
   assert(h>=target+1);assert(!(f>>key));
   bool ok=test(A,N-1,y,t,id);rows++;if(!ok)passed++;
 }
 cerr<<rows<<" cases "<<visits<<" nodes "<<passed<<" open"<<endl;
 return !rows||passed;
}
