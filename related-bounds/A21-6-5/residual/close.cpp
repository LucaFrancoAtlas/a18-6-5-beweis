#include "grid.h"
using word=uint16_t;
using List=array<word,18>;
struct Query{m t,y,z,index;array<word,42> q;};
struct Accepted{Query R;List L;};
static_assert(sizeof(Accepted)==136);
m sub[3900];ifstream src[71];
m ls[21][21];int d[21],amount[21];m cand[21][1024];long long tested=0;
void extendsets(m avail,m done,int k){
 if(!k){EACH(i,done){assert(amount[i]<1024);cand[i][amount[i]++]=done;}return;}
 while(pc(avail)>=k){
   int i=lo(avail);avail&=avail-1;
   m next=avail;EACH(j,done)next&=~ls[j][i];
   extendsets(next,done|(1<<i),k-1);
 }
}
bool impossible(int v,int iter){
    int need=28-d[v];if(need<=0)return false;
    int n=amount[v];
    vector<m> classes[28];
    int k=0;
    for(int h=0;h<n;h++){
        m b=cand[v][iter==0?h:n-1-h];int j=0;
        for(;j<k;j++){
           bool ok=true;for(m a:classes[j])if(pc(a&b)<3){ok=false;break;}
           if(ok)break;
        }
        if(j==k&&++k>=need)return false;classes[j].push_back(b);
    }
    return true;
}
ofstream of;
long long status[3][4],mx[3],mi[3]={100000,100000,100000},tot[3],idx[71],toss[71];
void solve(U key,Accepted&v){
 auto &R=v.R;int t=R.t,y=R.y,z=R.z;
 assert(t>=5&&t<71&&t!=29&&y<20&&z<20&&y!=z);
 auto&f=src[t];if(!f.is_open())f.open("r"+to_string(t),ios::binary);
 array<m,55> data;f.seekg(R.index*220ULL);f.read((char*)data.data(),220);
 assert(f&&data[0]==R.t&&data[1]==R.y&&data[2]==R.z);
 vector<m> F(data.begin()+3,data.end());
 int p[21],l[18],n=0;for(int i=0;i<20;i++)if(i!=y&&i!=z)p[i]=n,l[n++]=i;
 Part P;
 for(m u:F)if(u>>z&1){
    m r=0;EACH(i,u)if(i<20&&i!=y&&i!=z)r|=1<<p[i];
    P.add(r,(u>>y)&1);
 }
 Canon c(P);assert(c.key==key);int len=28-P.a-P.b;assert(len>=16&&len<=18);
 for(int j=0;j<len;j++){
    m q=1<<z;assert(v.L[j]>0&&v.L[j]<=3060);
    EACH(i,sub[816+v.L[j]])q|=1<<l[c.numbering[i]];
    F.push_back(q);
 }
 memset(ls,0,sizeof(ls));memset(d,0,sizeof(d));memset(amount,0,sizeof(amount));
 for(m u:F){
   assert(pc(u)==5&&u<1<<21);
   EACH(i,u){d[i]++;EACH(j,u)if(i<j){
      assert(!(ls[i][j]&u));ls[i][j]|=u^(1<<i)^(1<<j);
   }}
 }
 assert(d[20]==29&&d[y]==29&&d[z]==28);
 extendsets(((1<<20)-1)^(1<<y)^(1<<z),0,5);
 int count=accumulate(amount,amount+21,0)/5;
 int k=len-16;
 mi[k]=min<long long>(mi[k],count);mx[k]=max<long long>(mx[k],count);tot[k]+=count;
 // Save the original triples of lists, including their original 21 point labels.
 array<m,74> record{};record[0]=t;record[1]=y;record[2]=z;record[3]=R.index;
 copy(F.begin(),F.end(),record.begin()+4);of.write((char*)record.data(),sizeof(record));
 pair<int,int> order[18];for(int i=0;i<18;i++)order[i]={amount[l[i]]+3*d[l[i]],l[i]};sort(order,order+18);
 int how=3;idx[t]++;
 for(auto [score,w]:order){
    if(d[w]+amount[w]<28){how=0;break;}
    if(impossible(w,0)){how=1;break;}
    if(impossible(w,1)){how=2;break;}
 }
 status[k][how]++;
 if(how==3){
    cout<<"open "<<tested<<" "<<t<<" "<<y<<" "<<z;for(m b:F)cout<<" "<<b;cout<<endl;
    toss[t]++;
 }
 tested++;
}
int main(){
 int n=0;for(int e:{3,4})for(m i=1;i<=points;i++)if(pc(i)==e)sub[++n]=i;
 of.open("cores.bin",ios::binary);
 U key;int part,len,rows,tree,queries,feasible,records;
 while(cin>>key>>part>>len>>rows>>tree>>queries>>feasible>>records){
   ifstream f("pending/"+to_string(key)+"-"+to_string(part),ios::binary);assert(f.good());
   Accepted v;int count=0;
   while(f.read((char*)&v,sizeof(v))){count++;solve(key,v);}
   assert(f.eof()&&!f.gcount()&&count==records);
 }
 of.close();assert(of&&cin.eof());
 for(int i=0;i<3;i++){cout<<i+16<<" "<<mi[i]<<" "<<mx[i]<<" "<<tot[i];for(auto v:status[i])cout<<" "<<v;cout<<endl;}
 for(int t=5;t<71;t++)if(t!=29)cout<<"bytype "<<t<<" "<<idx[t]<<" "<<toss[t]<<endl;
 cerr<<tested<<" cpu "<<clock()/double(CLOCKS_PER_SEC)<<endl;
}
