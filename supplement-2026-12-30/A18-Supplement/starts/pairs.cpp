// Enumerate the two anchors forced by one pair of adjacent leaves.
#include <array>
#include <bitset>
#include <vector>
#include <iostream>
#include <stdexcept>
using namespace std;
using B=bitset<128>;
int pc(int x){return __builtin_popcount((unsigned)x);}
void check(bool x){if(!x)throw runtime_error("local bound failed");}
vector<int> words;
vector<int> pool;
B nb[128];
long long countByDegree[21];
void verify(){
    int r=words.size(), cover[17]={};
    for(int w:words)for(int k=w;k;k&=k-1){
        int i=__builtin_ctz((unsigned)k);check(!(cover[i]&(w^(1<<i))));
        cover[i]|=w^(1<<i);
    }
    int t=0,pairs=0;
    for(int i=0;i<17;i++){
        if(pc(cover[i])<=6)t++;
        if(pc(cover[i])==15)for(int j=0;j<i;j++)
            if(pc(cover[j])==15 && !(cover[i]>>j&1))pairs++;
    }
    check(1<=pairs&&pairs<=2);
    check(r<20);
    if(r==19)check(t==0);
    if(r==18&&pairs==2)check(t<=1);
    if(r==17&&pairs==2)check(t<=3);
    countByDegree[r]++;
}
void extendAnchor(B P){
    if(words.size()>=17)verify();
    while(words.size()+P.count()>=17&&P.any()){
        int i=P._Find_first();P.reset(i);
        words.push_back(pool[i]);
        extendAnchor(P&nb[i]);
        words.pop_back();
    }
}
int main(){
    for(int shape=0;shape<2;shape++){
        words.assign(10,0);
        int q=2;
        for(int i=0;i<5;i++){words[i]|=1;words[i+5]|=2;}
        for(int i=0;i<5;i++)for(int j=0;j<5;j++){
            int next=shape?(j<3?(j+1)%3:7-j):(j+1)%5;
            if(i==j||i==next)continue;
            words[i]|=1<<q;words[j+5]|=1<<q;q++;
        }
        check(q==17);
        pool.clear();
        for(int w=1;w<1<<17;w++)if(pc(w)==4){
            bool fit=true;
            for(int z:words)if(pc(z&w)>1)fit=false;
            if(fit)pool.push_back(w);
        }
        check(pool.size()<128);B P;
        for(int i=0;i<(int)pool.size();i++){
            P.set(i);nb[i].reset();
            for(int j=0;j<i;j++)if(pc(pool[i]&pool[j])<=1){nb[i].set(j);nb[j].set(i);}
        }
        for(auto& c:countByDegree)c=0;
        extendAnchor(P);
        cout<<shape<<" pool="<<pool.size()<<" r17="<<countByDegree[17]<<" r18="<<countByDegree[18]<<" r19="<<countByDegree[19]<<" r20="<<countByDegree[20]<<endl;
    }
}
