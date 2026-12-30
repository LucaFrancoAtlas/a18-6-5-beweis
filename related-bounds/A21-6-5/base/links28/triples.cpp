#include<bits/stdc++.h>
using namespace std;
using m=unsigned;
using cnt=array<unsigned long long,7>;
cnt memo[1<<18];int seen[1<<18];
vector<m> inc[18];int tick;
cnt solve(m p){
    if(!p)return {1,0,0,0,0,0,0};
    if(seen[p]==tick)return memo[p];
    seen[p]=tick;
    cnt r=solve(p&(p-1));
    int x=__builtin_ctz(p);
    for(m u:inc[x])if((p&u)==u){
        cnt v=solve(p^u);for(int j=1;j<=6;j++)r[j]+=v[j-1];
    }
    return memo[p]=r;
}
int main(){
    for(int t=0;t<5;t++){
        array<m,30> L;for(m &b:L)cin>>b;assert(cin);
        for(int i=0;i<20;i++)for(int j=i+1;j<20;j++){
            m ij=(1<<i)|(1<<j);
            if(any_of(L.begin(),L.end(),[&](m b){return (b&ij)==ij;}))continue;
            ++tick;
            int bits[18],n=0;
            for(int x=0;x<20;x++)if(x!=i&&x!=j)bits[n++]=1<<x;
            for(auto&v:inc)v.clear();
            int allowed=0;
            for(int x=0;x<18;x++)for(int y=x+1;y<18;y++)for(int z=y+1;z<18;z++){
                m tri=bits[x]|bits[y]|bits[z];
                bool good=true;
                for(m b:L)if(__builtin_popcount(b&(tri|ij))>=3){good=false;break;}
                if(good){inc[x].push_back((1<<x)|(1<<y)|(1<<z));allowed++;}
            }
            cnt r=solve((1<<18)-1);
            cout<<t<<" "<<i<<" "<<j<<" "<<allowed;
            for(auto k:r)cout<<" "<<k;cout<<"\n";
        }
    }
    assert(tick==50);
}
