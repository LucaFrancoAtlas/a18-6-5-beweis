#include "head.h"
#include "tiny.h"
template<class Solver> bool choose(const vector<m>& v,int k,long long lim=1000000){
 vector<m>B=v;Solver S;cutoff=nodes+lim;return S.solve(B.data(),B.size(),k,1);
}
bool direct(const vector<m>&v,int k,int pos=0,vector<m> old={}){
 if(!k)return true;
 for(int i=pos;i+k<=(int)v.size();++i){
    bool ok=true;for(m b:old)if(pc(b&v[i])>1)ok=false;
    if(ok){old.push_back(v[i]);if(direct(v,k-1,i+1,old))return true;old.pop_back();}
 }
 return false;
}
int main(){
 mode=1;init();
 mt19937 gen(190621);
 for(int j=0;j<800;j++){
    int n=gen()%18,k=1+gen()%7;
    vector<m>v;
    while(int(v.size())<n){
       m b=0;while(pc(b)<4)b|=1<<(gen()%16);v.push_back(b);
    }
    bool ok=direct(v,k);assert(choose<Fast128>(v,k)==ok);assert(choose<Filter>(v,k)==ok);
 }
 // Disjoint, equal, overlapping on two points and insufficiently many.
 for(auto v:vector<vector<m>>{{15,240,3840},{15,15,3840},{15,51,3840},{15,240}}){
    bool ok=v.size()==3&&v[1]==240;
    assert(choose<Fast128>(v,3)==ok&&choose<Filter>(v,3)==ok);
    assert(choose<Fast128>(v,3,1)&&choose<Filter>(v,3,1));
 }
 // Test the projection of two existing stars, using an actual third star as a positive control.
 ifstream f("../all21/edges.txt");ifstream pool("pool21");
 string key;int t,i,j;f>>key>>t>>i>>j;assert(key=="edge"&&t==0);
 vector<m>P;for(int u=0;u<30;u++){m b;pool>>b;P.push_back(b|(1<<20));}
 vector<m>R;int y=(1<<21)-1,z=y;
 for(int a=0;a<60;a++){m b;f>>b;assert(f);if(!b)continue;if(a<30){P.push_back(b);y&=b;}else{R.push_back(b);z&=b;}}
 assert(pc(y)==1&&pc(z)==1&&y!=z);
 int M=((1<<20)-1)^y;sort(P.begin(),P.end());P.erase(unique(P.begin(),P.end()),P.end());
 Pair pair;for(m b:P)pair.add(_pext_u32(b,M));
 int w=__builtin_ctz(_pext_u32(z,M));
 int num=0;
 for(m q:Z)if(q>>w&1){
    m v=_pdep_u32(q,M);
    bool ok=true;for(m b:P)if(pc(v&b)>2)ok=false;
    if(ok)num++;
 }
 assert(num==pair.count(w));
 for(m b:R)if(!(b&(y|(1<<20)))){
    m q=_pext_u32(b,M);
    assert(pc(q)==5&&(q>>w&1));
    int k=lower_bound(Z.begin(),Z.end(),q)-Z.begin();
    assert(k<int(Z.size())&&Z[k]==q&&!(pair.ban.w[k/64]>>(k%64)&1));
 }
 cout<<"800 exhaustive graph comparisons, positive and negative controls and 21-point projection OK"<<endl;
}
