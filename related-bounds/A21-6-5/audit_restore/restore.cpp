#include <bits/stdc++.h>
using namespace std;
using m=uint32_t;
using U=uint64_t;
using List=array<uint16_t,18>;
struct Record{m t,y,z;array<m,52> f;};
struct Query{m t,y,z,index;array<uint16_t,42> q;};
struct Accepted{Query r;List l;};
struct Core{m t,y,z,index;array<m,70> f;};
static_assert(sizeof(Record)==220 && sizeof(Query)==100 && sizeof(Accepted)==136 && sizeof(Core)==296);
int pc(m a){return __builtin_popcount(a);}
int low(m a){return __builtin_ctz(a);}
void need(bool b,const char* s){if(!b)throw runtime_error(s);}
m decode[3877];
struct Grid{
 int a,b;vector<m> A,B;
 explicit Grid(U key){
   a=(key>>43)&7;b=(key>>40)&7;
   need(5<=b&&b<=a&&a<=6,"grid dimensions");
   A.resize(a);B.resize(b);int n=0;
   for(int i=0;i<a;i++){
      for(int j=0;j<b;j++)if(key>>(6*(b-1-j)+i)&1){
         need(n<18&&pc(A[i])<3&&pc(B[j])<3,"grid intersection");
         A[i]|=1u<<n;B[j]|=1u<<n;n++;
      }
      while(pc(A[i])<3){need(n<18,"grid row deficit");A[i]|=1u<<n++;}
   }
   for(int j=0;j<b;j++)while(pc(B[j])<3){
      need(n<18,"grid column deficit");B[j]|=1u<<n++;
   }
   sort(A.begin(),A.end());sort(B.begin(),B.end());
 }
};
int restore(const Grid&g,const Record&src,const Accepted&hit,const Core&core){
 const Query&q=hit.r;
 need(src.t==q.t&&src.y==q.y&&src.z==q.z,"source header");
 need(core.t==q.t&&core.y==q.y&&core.z==q.z&&core.index==q.index,"core header");
 need(q.y<20&&q.z<20&&q.y!=q.z,"centre labels");
 const m X=1u<<20,Y=1u<<q.y,Z=1u<<q.z,R=(X-1)^(Y|Z);
 // Point signatures are positions in the ordered first-centre rows avoiding z.
 array<m,20> left={};array<m,18> right={};int k=0;
 for(int i=0;i<52;i++){
    m v=src.f[i];
    need(v==core.f[i]&&v<(1u<<21)&&pc(v)==5,"source block");
    need(i<29 ? (v&X)!=0 : (!(v&X)&&(v&Y)),"centre order");
    if(i<29&&!(v&Z)){
       need(q.q[k]>=1&&q.q[k]<=3876,"signature index");
       for(m a=v&R;a;a&=a-1)left[low(a)]|=1u<<k;
       for(m a=decode[q.q[k]];a;a&=a-1)right[low(a)]|=1u<<k;
       k++;
    }
 }
 need(k==23||k==24,"signature length");
 array<m,18> inverse={};m seen=0;
 for(int j=0;j<18;j++){
    m candidates=0;
    for(m a=R;a;a&=a-1)if(left[low(a)]==right[j])candidates|=a&-a;
    need(pc(right[j])>=4&&pc(candidates)==1&&!(seen&candidates),"signature bijection");
    inverse[j]=candidates;seen|=candidates;
 }
 need(seen==R,"inverse domain");
 auto original=[&](m mask){
    m r=0;for(;mask;mask&=mask-1)r|=inverse[low(mask)];return r;
 };
 // Check every non-z projection, then both families of z-triples.
 k=0;vector<m> A,B;int shared=0;
 for(m v:src.f){
    if((v&X)&&(v&Y)){need(!(v&Z),"covered XYZ");shared++;}
    if(v&Z){
       need(pc(v&R)==3,"z projection");
       ((v&X)?A:B).push_back(v&R);
    }else{
       need(k<42&&q.q[k]>=1&&q.q[k]<=3876,"query code");
       need(original(decode[q.q[k]])==(v&R),"non-z projection");k++;
    }
 }
 need(shared==6&&k==52-g.a-g.b,"number of projections");
 for(;k<42;k++)need(!q.q[k],"query padding");
 bool exchanged=A.size()<B.size();if(exchanged)swap(A,B);
 auto same=[&](vector<m> canonical,vector<m> actual){
    for(m&v:canonical)v=original(v);
    sort(actual.begin(),actual.end());sort(canonical.begin(),canonical.end());
    return canonical==actual;
 };
 need(same(g.A,A)&&same(g.B,B),"grid triple families");
 int len=28-g.a-g.b,prev=0;
 for(int i=0;i<18;i++){
    int code=hit.l[i];
    if(i<len){
       need(code>prev&&code<=3060,"list entry order");prev=code;
       need((Z|original(decode[816+code]))==core.f[52+i],"restored z block");
    }else need(!code&&!core.f[52+i],"zero padding");
 }
 // Check the completed core on the 21 original points.
 m pairs[21][21]={};int degrees[21]={},zdegree[21]={};
 for(int h=0;h<52+len;h++){
    m b=core.f[h];
    for(m w=b;w;w&=w-1){
       int i=low(w);degrees[i]++;
       if(b&Z)zdegree[i]++;
       for(m u=w&(w-1);u;u&=u-1){
          int j=low(u);m& prior=pairs[i][j];
          need(!(prior&b),"repeated triple");
          prior|=b^(1u<<i)^(1u<<j);
       }
    }
 }
 need(degrees[20]==29&&degrees[q.y]==29&&degrees[q.z]==28,"centre degrees");
 for(int i=0;i<21;i++)if(i!=int(q.z))need(zdegree[i]>=4&&zdegree[i]<=6,"z-link degree");
 return exchanged;
}
template<class T> void get(ifstream&in,T&v){
 in.read(reinterpret_cast<char*>(&v),sizeof(T));need(bool(in),"short binary record");
}
int main(int argc,char**argv){
 long long total=0;
 try{
   need(argc==2,"expected residual directory");string base=string(argv[1])+"/";
   int id=0;for(int e:{3,4})for(m a=0;a<1u<<18;a++)if(pc(a)==e)decode[++id]=a;
   need(id==3876,"codebook");
   ifstream scan(base+"scan.txt"),cores(base+"cores.bin",ios::binary),source[71];
   need(bool(scan)&&bool(cores),"missing summary or cores");
   set<pair<U,int>> jobs;set<pair<m,m>> positive;map<array<int,3>,int> counts;
   int controls=0,allqueries=0;string line;
   while(getline(scan,line)){
      istringstream in(line);U key;int part,len,rows,nodes,queries,passed,n;
      need(bool(in>>key>>part>>len>>rows>>nodes>>queries>>passed>>n),"summary row");
      string extra;need(!(in>>extra),"extra summary field");
      need(jobs.emplace(key,part).second,"duplicate job");
      Grid g(key);need(len==28-g.a-g.b,"summary grid length");
      need((part==0||(5<=part&&part<=10))&&0<=passed&&passed<=queries&&passed<=n,"job counts");
      allqueries+=queries;
      ifstream f(base+"pending/"+to_string(key)+"-"+to_string(part),ios::binary);
      need(bool(f),"missing pending file");int nonempty=0;Record raw={};
      pair<m,m>prev={0,0};List previous={};
      for(int i=0;i<n;i++){
         Accepted h;Core c;get(f,h);get(cores,c);auto&q=h.r;
         need(5<=q.t&&q.t<=70&&q.t!=29&&(!part||q.t%6==part%6),"source partition");
         pair<m,m>cur={q.t,q.index};
         if(cur!=prev){
            need(positive.insert(cur).second,"duplicated query group");nonempty++;
            ifstream&src=source[q.t];
            if(!src.is_open())src.open(base+"r"+to_string(q.t),ios::binary);
            src.seekg(uint64_t(q.index)*sizeof(Record));get(src,raw);prev=cur;
         }else need(previous<h.l,"duplicate or unsorted hit");
         previous=h.l;
         int flipped=restore(g,raw,h,c);
         counts[{g.a,g.b,flipped}]++;
         if(!total){
           auto negative=[&](Accepted bad,Core changed,Record sourceRow){
             bool caught=false;
             try{restore(g,sourceRow,bad,changed);}catch(const runtime_error&){caught=true;}
             need(caught,"mutation survived");controls++;
           };
           Core changed=c;changed.f[52]^=1;negative(h,changed,raw);
           changed=c;swap(changed.f[0],changed.f[1]);negative(h,changed,raw);
           Accepted bad=h;bad.r.q[0]=0;negative(bad,c,raw);
           bad=h;bad.l[0]=0;negative(bad,c,raw);
           Record changedSource=raw;changedSource.z=21;negative(h,c,changedSource);
         }
         ++total;
      }
      need(f.peek()==EOF&&nonempty==passed,"job length or positive count");
   }
   need(scan.eof()&&cores.peek()==EOF,"trailing records");
   need(jobs.size()==283&&positive.size()==4073&&total==123026&&allqueries==6323070,"summary totals");
   cout<<"jobs "<<jobs.size()<<" queried "<<allqueries<<" positive "<<positive.size()<<" restored "<<total<<" mutations_rejected "<<controls<<'\n';
   cout<<"a b exchanged hits\n";for(auto [k,v]:counts)cout<<k[0]<<' '<<k[1]<<' '<<k[2]<<' '<<v<<'\n';
 }catch(const exception&e){cerr<<"Record "<<total<<" failed: "<<e.what()<<'\n';return 1;}
}
