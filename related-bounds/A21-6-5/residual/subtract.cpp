#include <bits/stdc++.h>
using namespace std;
using m=unsigned;
int pc(m a){return __builtin_popcount(a);}
int low(m a){return __builtin_ctz(a);}
constexpr m n=20, all=(1u<<n)-1;
constexpr int X=20;
using Pack=array<int,30>;
using Trip=array<int,3>;
struct Row{int to[3];};
struct Root{
    int loc; // role of point X in link
    int mate; // role of partner of X
    Trip tri[6];
    vector<Trip> tests[6];
};
vector<m> L[71]; bool forbidden[1<<20];
int imageBit[20];
Row allrows[36];
int base,side;
long long visits[7],passed[71];
set<Pack> byPoint;
Root prep(const vector<m>&A,int loc){
    Root R{};R.loc=loc; m f=all^(1u<<loc);
    int rowof[20];fill(rowof,rowof+20,-1);rowof[loc]=99;int j=0;
    for(m b:A)if(b>>loc&1){
        int k=0;
        for(m s=b^(1u<<loc);s;s&=s-1){
            int v=low(s);R.tri[j][k++]=v;assert(rowof[v]==-1);rowof[v]=j;f^=1u<<v;
        }j++;
    }
    assert(j==6&&pc(f)==1);R.mate=low(f);
    for(m b:A)if(!(b>>loc&1)){
        for(m p=b;p;p&=p-1){
            Trip tri;int top=-1,k=0;for(m s=b^(p&-p);s;s&=s-1){
                int v=low(s);tri[k++]=v;top=max(top,rowof[v]);
            }
            R.tests[top].push_back(tri);
        }
    }
    return R;
}
void save(int idx){
    passed[idx]++;
    Pack pack{};int j=0;
    for(m b:L[idx]){
        int a=1<<side;for(m s=b;s;s&=s-1)a|=imageBit[low(s)];
        assert(pc(a)==5);pack[j++]=a;
    }
    assert(j==(idx<5?30:29));
    sort(pack.begin(),pack.end());
    byPoint.insert(pack);
}
void step(const Root& R,int depth,int freeRows,int idx){
    visits[depth]++;
    if(depth==6){save(idx);return;}
    auto T=R.tri[depth];auto &tests=R.tests[depth];
    for(int available=freeRows;available;available&=available-1){
        int i=low(available);
        for(int j=0;j<6;j++){
            const Row &row=allrows[i*6+j];
            for(int k=0;k<3;k++)imageBit[T[k]]=row.to[k];
            bool ok=true;
            for(const auto&t:tests)if(forbidden[imageBit[t[0]]|imageBit[t[1]]|imageBit[t[2]]]){ok=false;break;}
            if(ok)step(R,depth+1,freeRows^(1<<i),idx);
        }
    }
}
int main(int argc,char**argv){
    cin.tie(nullptr);ios::sync_with_stdio(false);
    assert(argc==3);
    for(int t=0;t<71;t++){
        int counts[20]={};
        for(int j=0;j<(t<5?30:29);j++){
            int b;if(!(cin>>b))return 2;
            assert(pc(b)==4&&b<(1<<20));
            for(auto a:L[t])assert(pc(a&b)<2);
            L[t].push_back(b);
        }
    }
 for(base=atoi(argv[1]);base<29;base+=atoi(argv[2]))for(side=0;side<20;side++){
    int d=0; m others=all;
    for(m b:L[base])if(b>>side&1)d++,others&=~b;
    if(d!=6)continue;
    assert(pc(others)==1);byPoint.clear();passed[29]=0;
    for(m b:L[base])for(m v=b;v;v&=v-1)forbidden[b^(v&-v)]=false;
    int r=0;
    for(m b:L[base]){
        for(m v=b;v;v&=v-1)forbidden[b^(v&-v)]=true;
        if(b>>side&1){
            Trip T;int j=0;
            for(m s=b^(1u<<side);s;s&=s-1)T[j++]=low(s);
            do{
                Row R;for(int k=0;k<3;k++)R.to[k]=1<<T[k];allrows[r++]=R;
            }while(next_permutation(T.begin(),T.end()));
        }
    }
    assert(r==36);
    int roots=0;
    for(int i=29;i==29;i++){
        for(int j=0;j<20;j++){
            int count=0;for(m b:L[i])count+=b>>j&1;
            if(count!=6)continue;
            roots++;Root R=prep(L[i],j);
            imageBit[R.loc]=1<<X;
            imageBit[R.mate]=others;
            step(R,0,63,i);
        }
    }
    cout<<base<<" "<<side<<" "<<passed[29]<<" "<<byPoint.size()<<endl;
    for(m b:L[base])for(m v=b;v;v&=v-1)forbidden[b^(v&-v)]=false;
 }
}
