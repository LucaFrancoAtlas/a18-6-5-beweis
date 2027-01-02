// Generates an untrusted branching suggestion. Leaf and cut conditions
// as well as both children of every split are rechecked in Lean.
#include <bitset>
#include <vector>
#include <iostream>
#include <stdexcept>
#include <algorithm>
#include <cstdint>
#include <map>
#include <array>
using namespace std;
using B=bitset<320>;
using Row=array<int,15>;
struct Cover {B bits; unsigned char code;};
vector<int> W;
vector<Cover> P;
B compat[320];
map<Row,int> labels;
Row path;
long long visits=0, leaves=0;
void u16(int x){ cout.put(char(x & 255));cout.put(char((x>>8)&255)); }
void visit(B U,int k) {
    ++visits;
    if(k==0){
        auto r=path;
        sort(r.begin(),r.end());
        auto it=labels.find(r);
        if(it==labels.end()) throw runtime_error("unlisted compatible partner");
        u16(it->second);
        labels.erase(it);
        ++leaves; return;
    }
    B A=U;
    unsigned char cols[15]={};
    for(int i=1;i<k&&A.any();i++){
        int z=0,m=-1;
        for(int j=0;j<int(P.size());j++)
            if(int x=int((P[j].bits&A).count());x>m)m=x,z=j;
        if(!m) throw runtime_error("invalid cover");
        cols[i]=P[z].code;
        A&=~P[z].bits;
    }
    for(int j=int(W.size())-1;j>=0;--j) if(A[j]){
        U.reset(j);
        u16(j+1);
        path[k-1]=W[j];
        visit(U&compat[j],k-1);
    }
    u16(0);
    cout.write(reinterpret_cast<char*>(cols+1),k-1);
}
int main(){
    ios::sync_with_stdio(false);
    int n,m;
    if(!(cin>>n>>m)||n<1||n>320||m<1||m>65536)return 2;
    W.resize(n);for(int& w:W)cin>>w;
    for(int i=0;i<m;i++){
        Row r; for(int& x:r)cin>>x;
        if(!cin||!labels.emplace(r,i).second)throw runtime_error("bad row");
    }
    B U;
    for(int i=0;i<n;++i){
        U.set(i);
        for(int j=0;j<n;++j)if(__builtin_popcount(W[i]&W[j])<=1)compat[i].set(j);
    }
    for(int i=0;i<16;++i)for(int j=i+1;j<16;++j){
        B bits;
        for(int k=0;k<n;++k)if((W[k]>>i&1)&&(W[k]>>j&1))bits.set(k);
        if(bits.any())P.push_back({bits,(unsigned char)(i+j*16)});
    }
    visit(U,15);
    if(!labels.empty())throw runtime_error("extra partner");
    cerr<<"tree nodes "<<(2*visits-1)<<" leaves "<<leaves<<endl;
    if(!cout.flush())return 3;
}
