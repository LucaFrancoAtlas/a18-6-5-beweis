#include <bits/stdc++.h>
using namespace std;
using P=array<int,20>;using B=array<int,29>;
struct Canon {
 B b,best; vector<P> maps;
 Canon(B in):b(in){best.fill(1<<20);search({});}
 void search(P c){
   while(true){
     vector<array<int,4>> n[20];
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
     for(int j=0;j<20;j++){
       int i=idx[j]; if(j&&(c[i]!=c[idx[j-1]]||n[i]!=n[idx[j-1]]))++col;
       t[i]=col;
     }
     if(col==19){
       B w={};
       for(int j=0;j<29;j++)for(int x=b[j];x;x&=x-1)w[j]|=1<<t[__builtin_ctz(x)];
       sort(w.begin(),w.end());
       if(w<best){best=w;maps.clear();}
       if(w==best)maps.push_back(t);
       return;
     }
     if(t!=c){c=t;continue;}
     int sz[20]={},k=-1;for(int a:c)sz[a]++;
     for(int j=0;j<=col;j++)if(sz[j]>1&&(k<0||sz[j]<sz[k]))k=j;
     for(int j=0;j<20;j++)if(c[j]==k){P d=c;d[j]=col+1;search(d);}
     return;
   }
 }
};
int main(){

 ios::sync_with_stdio(false);cin.tie(nullptr);
 map<B,int>M;ofstream maps("maps.txt"),aut("aut.txt"),out("reps.txt");
 B b;
 while(cin>>b[0]){
   for(int i=1;i<29;i++){cin>>b[i];assert(cin);}
   int seen[20]={};
   for(int x:b){assert(__builtin_popcount(x)==4&&x<(1<<20)); for(int m=x;m;m&=m-1){int v=__builtin_ctz(m);assert(!(seen[v]&x));seen[v]|=x^(1<<v);}}
   Canon c(b);auto z=M.emplace(c.best,(int)M.size());int id=z.first->second;
   if(z.second){
     for(int v:c.best)out<<v<<' ';out<<'\n';
     for(P p:c.maps){
       P pm;for(int i=0;i<20;i++)pm[c.maps.front()[i]]=p[i];aut<<id;
       for(int i:pm)aut<<' '<<i;aut<<'\n';
     }
   }
   maps<<id;for(int v:c.maps.front())maps<<' '<<v;maps<<'\n';
 }
 cerr<<"classes="<<M.size()<<endl;
}
