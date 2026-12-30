#include "grid.h"
using word=uint16_t;
using List=array<word,18>;
struct Query{m t,y,z,index;array<word,42> q;};
struct Accepted{Query R;List L;};
static_assert(sizeof(Accepted)==136);
static_assert(sizeof(Query)==100);
struct Node{int edge,i,after;};
vector<Node> trie;vector<List>D;
constexpr int K=4;
void build(int l,int r,int depth){
 for(int i=l,j;i<r;i=j){
    j=i+1;while(j<r&&D[j][depth]==D[i][depth])++j;
    int k=trie.size();trie.push_back({D[i][depth],i,0});
    if(depth+1<K)build(i,j,depth+1);
    trie[k].after=trie.size();
 }
}
constexpr int B=48;
using Mask=array<U,B>;Mask bad[3900];
m num[1<<18],sub[3900],n;
void init(){
 for(int e:{3,4})for(m i=1;i<=points;i++)if(pc(i)==e){num[i]=++n;sub[n]=i;}
 assert(n==3876);
 int q=0;
 for(m i=1;i<=points;i++)if(pc(i)==4){
   q++;
   EACH(j,i)bad[num[i^(1<<j)]][q>>6]|=1ull<<(q&63);
 }
 for(int j=817;j<=3876;j++){m v=sub[j];EACH(i,v)for(int w=0;w<B;w++)bad[j][w]|=bad[num[v^(1<<i)]][w];}
}
long long visits=0,passed=0,input=0,hit=0,scanned=0;int len;
ofstream out;
void examine(const Query&R,bool verify){
 Mask a{};int p=0;for(auto u:R.q)if(u){p++;for(int j=0;j<B;j++)a[j]|=bad[u][j];}
 assert(p==len+24);
 long long before=hit;
 int i=0;
 while(i+1<(int)trie.size()){
    const Node& h=trie[i];int v=h.edge;
    if((a[v>>6]>>(v&63))&1){i=h.after;continue;}
    ++i;
    if(i<h.after)continue;
    int stop=trie[i].i;
    for(int k=h.i;k<stop;k++){
       const auto&r=D[k];
       int j=K;
       for(;j<len;j++){int b=r[j];if((a[b>>6]>>(b&63))&1)break;}
       if(j==len){
          hit++;Accepted candidate{R,r};
          out.write((char*)&candidate,sizeof(candidate));assert(out);
       }
    }
 }
 if(hit>before)passed++;
 if(verify){
    long long expected=0;
    for(auto&r:D){
       bool ok=true;
       for(int j=0;j<len&&ok;j++){
          m w=sub[816+r[j]];
          for(int k=0;k<p;k++)if(pc(w&sub[R.q[k]])>=3){ok=false;break;}
       }
       if(ok)++expected;
    }
    assert(hit-before==expected);
 }
}
int main(int argc,char**argv){
 assert(argc>=3);init();
 auto key=stoull(argv[1]);int a=(key>>43)&7,b=(key>>40)&7;len=28-a-b;
 string q=argv[1];
 ifstream file("db/"+q,ios::binary|ios::ate);
 assert(file.good());{
   auto size=file.tellg();assert(size>0&&size%sizeof(List)==0);file.seekg(0);
   D.resize(size/sizeof(List));file.read((char*)D.data(),size);assert(file);
   build(0,D.size(),0);
 }
 trie.push_back({0,(int)D.size(),0});
 out.open("pending/"+q+"-"+argv[2],ios::binary);assert(out);
 int stop=argc>3?atoi(argv[3]):INT_MAX;
 int start=atoi(argv[2]),end=start+1;if(start==0)start=5,end=11;
 for(int k=start;k<end;k++){
    ifstream f("bucket/"+q+"-"+to_string(k),ios::binary);
    assert(f.good());
    Query R;int i=0;
    while(i<stop&&f.read((char*)&R,sizeof(R))){examine(R,i++==0);input++;}
    if(i<stop)assert(f.eof()&&f.gcount()==0);
 }
 out.close();assert(out);
 cout<<key<<" "<<argv[2]<<" "<<len<<" "<<D.size()<<" "<<trie.size()-1<<" "<<input<<" "<<passed<<" "<<hit<<endl;
 cerr<<key<<" "<<argv[2]<<" "<<input<<" "<<clock()/double(CLOCKS_PER_SEC)<<endl;
}
