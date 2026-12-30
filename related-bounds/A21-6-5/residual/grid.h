#include<bits/stdc++.h>
using namespace std;
using m=unsigned;using U=uint64_t;
constexpr m points=(1<<18)-1;
int pc(m x){return __builtin_popcount(x);}
int lo(m x){return __builtin_ctz(x);}
#define EACH(i,M) for(m w_##i=(M),i;w_##i && ((i=lo(w_##i)),true);w_##i&=w_##i-1)
using perm=array<uint8_t,18>;
struct Part{
 int a=0,b=0;m A[6],B[6];
 void add(m w,int i){assert(pc(w)==3);if(i==0){assert(a<6);A[a++]=w;}else{assert(b<6);B[b++]=w;}}
 void arrange(){if(a<b){assert(a==5&&b==6);A[5]=0;swap(A,B);swap(a,b);}assert(5<=b&&b<=a&&a<=6);}
};
struct Canon{
 U key;perm numbering;
 Canon(Part P){
   P.arrange();
   int a=P.a,b=P.b;
   int I[18],J[18];fill(I,I+18,a);fill(J,J+18,b);
   for(int i=0;i<a;i++){EACH(u,P.A[i]){assert(I[u]==a);I[u]=i;}}
   for(int j=0;j<b;j++){EACH(u,P.B[j]){assert(J[u]==b);J[u]=j;}}
   int cols[6]={};
   for(int w=0;w<18;w++)if(I[w]<a&&J[w]<b){
     assert(!(cols[J[w]]>>I[w]&1));cols[J[w]]|=1<<I[w];
   }
   // Relabelling by row permutations and lexicographic sorting of columns.
   int p[6]={0,1,2,3,4,5},ri[7],cj[7];ri[a]=a;cj[b]=b;
   U best=~0ULL;
   do {
     int data[6];
     for(int j=0;j<b;j++){int q=0;EACH(i,cols[j])q|=1<<p[i];data[j]=q*8+j;}
     sort(data,data+b);U key=0;for(int j=0;j<b;j++)key=(key<<6)|(data[j]>>3);
     if(key>=best)continue;
     best=key;
     copy(p,p+a,ri);for(int j=0;j<b;j++)cj[data[j]&7]=j;
   }while(next_permutation(p,p+a));
   key=best|(U(a)<<43)|(U(b)<<40);
   int pos[18];for(int w=0;w<18;w++)pos[w]=(ri[I[w]]*8+cj[J[w]])*32+w;
   sort(pos,pos+18);for(int v=0;v<18;v++)numbering[v]=pos[v]&31;
 }
};
struct Shape{
 U key;Part P;vector<perm> sym;long long cnt=0;
 void init(U k){
    key=k;int a=(k>>43)&7,b=(k>>40)&7;
    int cells[7][7]={},c=0;int left[6];fill(left,left+6,3);
    for(int i=0;i<a;i++){
       int free=3;
       for(int j=0;j<b;j++)if(k>>(6*(b-1-j)+i)&1){cells[i][j]=1;free--;left[j]--;c++;}
       cells[i][b]=free;assert(free>=0);
    }
    for(int j=0;j<b;j++){assert(left[j]>=0);cells[a][j]=left[j];}
    cells[a][b]=18-3*a-3*b+c;assert(cells[a][b]>=0);
    int base[7][7];int n=0;P.a=a;P.b=b;fill(P.A,P.A+6,0);fill(P.B,P.B+6,0);
    for(int i=0;i<=a;i++)for(int j=0;j<=b;j++){
       base[i][j]=n;for(int u=0;u<cells[i][j];u++,n++){
          if(i<a)P.A[i]|=1<<n;
          if(j<b)P.B[j]|=1<<n;
       }
    }
    assert(n==18&&Canon(P).key==key);
    int r[7]={0,1,2,3,4,5,6},v[7]={0,1,2,3,4,5,6};
    do{
       do{
          bool ok=true;
          for(int i=0;i<a&&ok;i++)for(int j=0;j<b;j++)if(cells[i][j]!=cells[r[i]][v[j]]){ok=false;break;}
          if(!ok)continue;
          perm h{};vector<pair<int,int>> repeated;
          for(int i=0;i<=a;i++)for(int j=0;j<=b;j++){
             int len=cells[i][j];assert(len==cells[r[i]][v[j]]);
             for(int u=0;u<len;u++)h[base[i][j]+u]=base[r[i]][v[j]]+u;
             if(len>=2)repeated.push_back({base[i][j],len});
          }
          function<void(int)> generate=[&](int h0){
             if(h0==(int)repeated.size()){sym.push_back(h);return;}
             auto [s,l]=repeated[h0];do{generate(h0+1);}while(next_permutation(h.begin()+s,h.begin()+s+l));
          };generate(0);
       }while(next_permutation(v,v+b));
    }while(next_permutation(r,r+a));
    assert(sym.size()>0);
 }
};
m mapset(m b,const perm&p){m r=0;EACH(i,b)r|=1<<p[i];return r;}
perm inverse(const perm&p){perm q;for(int i=0;i<18;i++)q[p[i]]=i;return q;}
template<class Fn>void local(Fn visit){
 string line;int n=0;
 while(getline(cin,line)){
    istringstream f(line);int deg[20]={};m covered[20]={};m Q[28];
    for(m&u:Q){f>>u;assert(f&&pc(u)==4);EACH(v,u){deg[v]++;covered[v]|=u;}}
    n++;if(*min_element(deg,deg+20)<4)continue;
    for(int x=0;x<20;x++)for(int y=0;y<20;y++)if(deg[x]>=deg[y]&&deg[y]>=5&&!(covered[x]>>y&1)){
        int k=0,pos[20];for(int i=0;i<20;i++)if(i!=x&&i!=y)pos[i]=k++;
        Part P;vector<m> F;
        for(m u:Q){
           m b=0;EACH(i,u)if(i!=x&&i!=y)b|=1<<pos[i];
           if(u>>x&1)P.add(b,0);else if(u>>y&1)P.add(b,1);else F.push_back(b);
        }
        Canon h(P);visit(h,F);
    }
 }
 assert(n==91167);
}
