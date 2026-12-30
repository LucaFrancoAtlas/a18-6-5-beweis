#include<bits/stdc++.h>
using namespace std;
using m=unsigned;using U=uint64_t;
using p18=array<int,18>;
int pc(m v){return __builtin_popcount(v);}
int low(m v){return __builtin_ctz(v);}
#define EACH(i,M) for(m w_##i=(M),i;w_##i && ((i=low(w_##i)),true);w_##i&=w_##i-1)
constexpr m mask=(1u<<18)-1, m19=mask*2+1;
m trans(m b,const p18&p){m r=0;EACH(i,b)r|=1u<<p[i];return r;}
using id=uint16_t;
using Row=array<id,22>;
struct Entry{U key;Row q;bool operator<(const Entry&e)const{return tie(key,q)<tie(e.key,e.q);} bool operator==(const Entry&e)const{return key==e.key&&q==e.q;}};
int t,y,z,g,swapOK; p18 s;vector<p18> group;int order[20];m X[30],A[30];
m subsets[4096];id rank0[1<<18];id image[40][4096];
int firstq;int nsubset;
m project(m b){m r=0;EACH(i,b)r|=1<<order[i];return r;}
void readcase(const char* path){
 ifstream f(path);f>>t>>y>>z>>g>>swapOK;assert(f&&t>=0&&t<5&&z==y+10&&g>0&&g<=36);
 group.resize(g);for(auto&p:group)for(int&i:p)f>>i;if(swapOK)for(int&i:s)f>>i;
 int k=0;for(int j=0;j<20;j++)order[j]=j==y?19:j==z?18:k++;assert(k==18);
 for(int j=0;j<30;j++){f>>A[j];assert(f&&pc(A[j])==4&&A[j]<1<<20);X[j]=project(A[j]);assert((X[j]&mask)==X[j]||pc(X[j]&mask)==3);for(int i=0;i<j;i++)assert(pc(X[i]&X[j])<=1);}
 int h=1;
 for(int k:{3,4}){if(k==4)firstq=h;for(m b=1;b<=mask;b++)if(pc(b)==k){rank0[b]=h;subsets[h++]=b;}}
 nsubset=h;assert(firstq==817&&nsubset==3877);
 for(int j=0;j<g+swapOK;j++){
   auto&p=j<g?group[j]:s;assert(trans(mask,p)==mask);
   for(m b:X){m extra=b&~mask;if(j==g&&extra)extra^=3<<18;assert(find(X,X+30,trans(b&mask,p)|extra)!=X+30);}
   for(int i=1;i<h;i++)image[j][i]=rank0[trans(subsets[i],p)];
 }
}
U getkey(Row q){U r=0;for(int i=0;i<6&&q[i]<firstq;i++)r|=U(q[i])<<(10*i);return r;}
template<class Fn>void canonical(const Row&r,Fn emit){
 int d=0;while(d<22&&r[d]<firstq)d++;
 assert(4<=d&&d<=6);
 U best=~0ULL,set=0;
 for(int j=0;j<g;j++){
    id a[6]; for(int i=0;i<d;i++)a[i]=image[j][r[i]];
    for(int i=1;i<d;i++)for(int k=i;k&&a[k]<a[k-1];--k)swap(a[k],a[k-1]);
    U val=0;for(int i=0;i<d;i++)val|=U(a[i])<<(10*i);
    if(val<best)best=val,set=0;
    if(val==best)set|=1ULL<<j;
 }
 while(set){
    int j=__builtin_ctzll(set);set&=set-1;
    Row q;for(int i=0;i<22;i++)q[i]=image[j][r[i]];
    sort(q.begin(),q.end());assert(getkey(q)==best);emit(Entry{best,q});
 }
}
