#include<bits/stdc++.h>
using namespace std;
int main(){int b[28],k=0,n=0;
while(cin>>b[0]){
for(int i=1;i<28;i++)cin>>b[i];
int d[20]={};
for(int v:b)for(int m=v;m;m&=m-1)d[__builtin_ctz(m)]++;
int z=*min_element(d,d+20);
assert(z>=3);
if(z==3){for(auto t:b)cout<<t<<" ";cout<<"\n";k++;}
n++;
}
cerr<<"low="<<k<<" all="<<n<<endl;
}
