#include <bits/stdc++.h>
using namespace std;
using P=array<int,18>;using B=array<int,22>;
struct Canon {
 B b,best; vector<P> maps;
 Canon(B in):b(in){best.fill(1<<20);search({});}
 void search(P c){
   while(true){
     vector<array<int,4>> n[18];
     for(int m:b){
       array<int,4> a;int k=0;
       for(int x=m;x;x&=x-1)a[k++]=c[__builtin_ctz(x)];
       assert(k==4);sort(a.begin(),a.end());
       for(int x=m;x;x&=x-1)n[__builtin_ctz(x)].push_back(a);
     }
     P idx,t; iota(idx.begin(),idx.end(),0);
     for(auto &d:n) sort(d.begin(),d.end());
     sort(idx.begin(),idx.end(),[&](int i,int j){return tie(c[i],n[i])<tie(c[j],n[j]);});
     int col=0;
     for(int j=0;j<18;j++){
       int i=idx[j]; if(j&&(c[i]!=c[idx[j-1]]||n[i]!=n[idx[j-1]]))++col;
       t[i]=col;
     }
     if(col==17){
       B w={};
       for(int j=0;j<22;j++)for(int x=b[j];x;x&=x-1)w[j]|=1<<t[__builtin_ctz(x)];
       sort(w.begin(),w.end());
       if(w<best){best=w;maps.clear();}
       if(w==best)maps.push_back(t);
       return;
     }
     if(t!=c){c=t;continue;}
     int sz[18]={},k=-1;for(int a:c)sz[a]++;
     for(int j=0;j<=col;j++)if(sz[j]>1&&(k<0||sz[j]<sz[k]))k=j;
     for(int j=0;j<18;j++)if(c[j]==k){P d=c;d[j]=col+1;search(d);}
     return;
   }
 }
};
int main(){
 B f[9]={};int j,t;ifstream s("grids.txt");while(s>>j>>t){
   for(int a=0;a<10;a++){s>>f[j][a];f[j][a]|=1<<(16+(a/5));}
 }
 map<B,int>M;ofstream maps("maps.txt"),aut("aut.txt"),out("reps.txt");
 while(cin>>j){
   B b=f[j];for(int i=10;i<22;i++)cin>>b[i];
   Canon c(b);auto z=M.emplace(c.best,(int)M.size());int id=z.first->second;
   if(z.second){
     for(int v:c.best)out<<v<<' ';out<<'\n';
     for(P p:c.maps){
       P pm;for(int i=0;i<18;i++)pm[c.maps.front()[i]]=p[i];aut<<id;
       for(int i:pm)aut<<' '<<i;aut<<'\n';
     }
   }
   maps<<id;for(int v:c.maps.front())maps<<' '<<v;maps<<'\n';
 }
 cerr<<"classes="<<M.size()<<endl;
}
