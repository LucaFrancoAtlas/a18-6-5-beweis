#include "grid.h"
using word=uint16_t;
using List=array<word,18>;
word num[1<<18];
struct Fam{
 Shape g;vector<List> L;
 void put(const Canon&h,const vector<m>&F){
    if(!g.cnt)g.init(h.key);
    g.cnt++;
    perm inv=inverse(h.numbering);
    m reduced[18];int n=0;
    for(m b:F)reduced[n++]=mapset(b,inv);
    for(auto&p:g.sym){
       List w={};int r=0;
       for(int i=0;i<n;i++){word u=num[mapset(reduced[i],p)];assert(u);w[r++]=u;}
       sort(w.begin(),w.begin()+r);L.push_back(w);
    }
 }
};
int main(){
 int n=0;for(m b=1;b<=points;b++)if(pc(b)==4)num[b]=++n;
 map<U,Fam> D;
 local([&](auto&h,auto&F){D[h.key].put(h,F);});
 for(auto&[k,v]:D){
    auto&L=v.L;long long start=L.size();
    sort(L.begin(),L.end());L.erase(unique(L.begin(),L.end()),L.end());
    ofstream out("db/"+to_string(k),ios::binary);
    out.write((char*)L.data(),sizeof(List)*L.size());out.close();assert(out);
    cout<<k<<" "<<v.g.P.a<<" "<<v.g.P.b<<" "<<v.g.cnt<<" "<<v.g.sym.size()<<" "<<start<<" "<<L.size()<<endl;
 }
}
