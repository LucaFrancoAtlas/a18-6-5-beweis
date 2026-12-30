#include <bits/stdc++.h>
using namespace std;
using m=unsigned;using U=uint64_t;
inline int pc(m x){return __builtin_popcount(x);}
constexpr int N=21,X=1<<20;
constexpr int K=12;
struct Bits{
 U w[K]{};
 int first()const{for(int j=0;j<K;j++)if(w[j])return 64*j+__builtin_ctzll(w[j]);return -1;}
 void set(int j){w[j>>6]|=1ULL<<(j&63);}
 void del(int j){w[j>>6]&=~(1ULL<<(j&63));}
 void keep(const Bits&b){for(int j=0;j<K;j++)w[j]&=b.w[j];}
 void remove(const Bits&b){for(int j=0;j<K;j++)w[j]&=~b.w[j];}
};
Bits bad[K*64];long long nodes=0;
bool clique(Bits P,int need){
 nodes++;
 if(need<=1)return need<=0||P.first()!=-1;
 Bits R=P;
 for(int k=1;k<need;k++){
    Bits Q=R;int i=Q.first();if(i<0)return false;
    while(i>=0){R.del(i);Q.del(i);Q.keep(bad[i]);i=Q.first();}
 }
 for(int i=R.first();i>=0;i=R.first()){
    P.del(i);R.del(i);Bits Q=P;Q.remove(bad[i]);
    if(clique(Q,need-1))return true;
 }
 return false;
}
vector<vector<m>> templates;
vector<m> all[N];
bool possible(const vector<m>&A,int w,int target,m centers,int&nc,int&d){
 d=0;for(auto b:A)d+=b>>w&1;
 vector<m> C;
 for(m q:all[w]){
   if(q&centers)continue;bool ok=true;for(m b:A)if(pc(b&q)>2){ok=false;break;}if(ok)C.push_back(q);
 }
 nc=C.size();assert(nc<64*K);Bits P;
 for(int i=0;i<nc;i++){bad[i]=Bits{};P.set(i);}
 for(int i=0;i<nc;i++)for(int j=0;j<i;j++)if(pc(C[i]&C[j])>2){bad[i].set(j);bad[j].set(i);}
 return clique(P,target-d);
}
int main(int argc,char**argv){
 ifstream f("pool21");string ln;while(getline(f,ln)){
   istringstream row(ln);m b;templates.emplace_back();
   while(row>>b)templates.back().push_back(b|X);
 }
 assert(templates.size()==71);
 for(m q=0;q<X;q++)if(pc(q)==5)for(int w=0;w<20;w++)if(q>>w&1)all[w].push_back(q);
 int cases=0,passed=0;
 while(getline(cin,ln)){
    istringstream row(ln);string key;row>>key;if(key!="edge")continue;
    int t,i,j;row>>t>>i>>j;
    vector<m>A=templates.at(t);
    m centers=X;int anchorSum=templates.at(t).size();
    for(int l=0;l<2;l++){
       m p; m anchor=X-1;
       for(int k=0;k<30;k++){row>>p;assert(row);if(!p){assert(k==0);continue;}assert(pc(p)==5&&p<2*X);A.push_back(p);anchor&=p;anchorSum++;}
       assert(pc(anchor)==1&&!(anchor&centers));centers|=anchor;
    }
    sort(A.begin(),A.end());A.erase(unique(A.begin(),A.end()),A.end());
    for(int v=0;v<(int)A.size();v++)for(int u=0;u<v;u++)assert(pc(A[v]&A[u])<3);
    cases++;
    int cap=t>=5?29:28;
    int up=anchorSum+18*cap; m left=(2*X-1)^centers;
    cout<<t<<" "<<i<<" "<<j<<" "<<A.size()<<" "<<anchorSum;
    while(left&&up>=590){
       int w=__builtin_ctz(left);left&=left-1;
       int nc,d;auto prev=nodes;
       int value=cap;
       while(!possible(A,w,value,centers,nc,d))value--;
       up-=cap-value;
       cout<<" "<<w<<" "<<d<<" "<<nc<<" "<<nodes-prev<<" "<<value;
    }
    if(up>=590){passed++;cerr<<ln<<endl;}cout<<" "<<up<<"\n";
 }
 cerr<<cases<<" edges "<<nodes<<" nodes "<<passed<<" survived"<<endl;
}
