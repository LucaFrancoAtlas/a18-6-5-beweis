#include "common.h"
struct R{int a,b,l;};
int pm[36][3],a[19],org[19];U banned[19][19][3];U permit[6][37];
vector<Entry> H;
long long visits[7],hits,roots,used;
struct Root{
 int label[19],n=0;array<int,4> quads[24];R rules[6][96];int sizes[6]{};
 Root(const vector<m>&Q,int v){
   int id[20];fill(id,id+20,-1);m covered=1<<v,tri[6];int r=0;
   for(m b:Q)if(b>>v&1){tri[r++]=b^(1<<v);assert(!(covered&tri[r-1]));covered|=b;}
   assert(r==6&&pc(covered)==19);
   int mate=low(((1<<20)-1)^covered);id[mate]=18;
   m seen=1<<mate;
   for(int d=0;d<6;d++){
     int best=-1; m sel=0;
     for(m g:tri)if(!(g&seen)){
       int val=0;
       for(m b:Q)if((b&g)&&!(b>>v&1)){int k=pc(b&seen);val+=k*(k-1)*100+k;}
       if(val>best)best=val,sel=g;
     }
     assert(pc(sel)==3);int slot=3*d;EACH(j,sel)id[j]=slot++;seen|=sel;
   }
   for(int i=0;i<20;i++)if(i!=v)label[id[i]]=i;
   for(m b:Q)if(!(b>>v&1)){
     int j=0;EACH(i,b)quads[n][j++]=id[i];
     auto w=quads[n++];for(int&i:w)if(i==18)i=-1;
     sort(w.begin(),w.end());
     for(int omit=0;omit<4;omit++){
       int z[3],pos=0;for(int l=0;l<4;l++)if(l!=omit)z[pos++]=w[l];
       if(z[0]<0)z[0]=18;
       assert(z[1]/3<z[2]/3);int k=z[2]/3;
       rules[k][sizes[k]++]={z[0],z[1],z[2]%3};
     }
   }
 }
};
U firstpermitted,second[36],third[36][36];
void initialize(int anchor){
 Root L(vector<m>(A,A+30),anchor);
 int h=0;
 for(int g=0;g<6;g++){
    int p[]={3*g,3*g+1,3*g+2};
    do{copy(p,p+3,pm[h++]);}while(next_permutation(p,p+3));
 }
 for(int j=0;j<19;j++){org[j]=order[L.label[j]];if(j==18)org[j]=18;}
 for(int b=0;b<L.n;b++){
   auto q=L.quads[b];
   for(int i:q)for(int j:q)if(i!=j)for(int k:q)if(k!=i&&k!=j&&k<18){
      for(int p=0;p<36;p++)for(int l=0;l<3;l++)if(pm[p][l]==k)banned[i][j][l]|=1ULL<<p;
   }
 }
 a[18]=18;
 // Canonical prefixes of ordered images of the first one, two, three triples.
 int action[36][36]={};
 for(int h=0;h<g;h++)for(int i=0;i<36;i++){
    int j=0;for(;j<36;j++){int l=0;for(;l<3;l++)if(group[h][org[pm[i][l]]]!=org[pm[j][l]])break;if(l==3)break;}
    assert(j<36);action[h][i]=j;
 }
 for(int i=0;i<36;i++){
    bool ok=true;for(int h=0;h<g;h++)if(action[h][i]<i)ok=false;
    if(!ok)continue;firstpermitted|=1ULL<<i;
    for(int j=0;j<36;j++)if(i/6!=j/6){
       bool ok=true;for(int h=0;h<g;h++)if(action[h][i]==i&&action[h][j]<j)ok=false;
       if(!ok)continue;second[i]|=1ULL<<j;
       for(int k=0;k<36;k++)if(i/6!=k/6&&j/6!=k/6){
          bool ok=true;for(int h=0;h<g;h++)if(action[h][i]==i&&action[h][j]==j&&action[h][k]<k)ok=false;
          if(ok)third[i][j]|=1ULL<<k;
       }
    }
 }
}
void add(const Root&R){
 hits++;
 m b[19];for(int i=0;i<19;i++)b[i]=1<<org[a[i]];
 Row out;
 for(int j=0;j<22;j++){
   auto u=R.quads[j];
   out[j]=rank0[mask&(b[u[0]]|b[u[1]]|b[u[2]]|b[u[3]])];assert(out[j]);
 }
 sort(out.begin(),out.end());
 canonical(out,[](auto x){H.push_back(x);});
}
template<int d>void rec(const Root&R,U left,int first=0,int next=0){
 visits[d]++;
 if constexpr(d==0){} // All first images are allowed before symmetry.
 U bad=0;
 for(int j=0;j<R.sizes[d];j++){
   auto h=R.rules[d][j];bad|=banned[a[h.a]][a[h.b]][h.l];
   if constexpr(d>=4)if((j&7)==7&&!(left&~bad))return;
 }
 U Q=left&~bad;
 if constexpr(d==0)Q&=firstpermitted;
 if constexpr(d==1)Q&=second[first];
 if constexpr(d==2)Q&=third[first][next];
 for(;Q;Q&=Q-1){
    int e=__builtin_ctzll(Q);
    copy(pm[e],pm[e]+3,a+3*d);
    if constexpr (d==5)add(R);else rec<d+1>(R,left&~(63ULL<<(e/6*6)),d==0?e:first,d==1?e:next);
 }
}
int main(int argc,char**argv){
 assert(argc==6);ios::sync_with_stdio(false);cin.tie(nullptr);
 readcase(argv[1]);int side=atoi(argv[2]);initialize(side?z:y);
 int start=atoi(argv[3]),stop=atoi(argv[4]);int n=0;
 string l;
 while(n<stop&&getline(cin,l)){
    if(n++<start)continue;
    vector<m>Q(28);istringstream f(l);int deg[20]={};
    for(m&b:Q){f>>b;assert(f&&pc(b)==4&&b<(1<<20));EACH(i,b)deg[i]++;}
    if(*min_element(deg,deg+20)<4)continue;
    used++;
    for(int i=0;i<20;i++)if(deg[i]==6){Root r(Q,i);assert(r.n==22);roots++;rec<0>(r,(1ULL<<36)-1);}
 }
 assert(n==stop);
 sort(H.begin(),H.end());H.erase(unique(H.begin(),H.end()),H.end());
 ofstream out(argv[5],ios::binary);
 long long ctr[7]={};
 for(auto&h:H){int d=0;while(d<22&&h.q[d]<firstq)d++;ctr[d]++;out.write((char*)&h.q,sizeof(Row));}
 out.close();assert(out);
 cout<<t<<" "<<side<<" "<<start<<" "<<stop<<" "<<used<<" "<<roots<<" "<<hits<<" "<<H.size()<<" "<<ctr[4]<<" "<<ctr[5]<<" "<<ctr[6];
 for(int j=0;j<6;j++)cout<<" "<<visits[j];cout<<endl;
 cerr<<t<<" "<<side<<" "<<start<<" "<<stop<<" cpu "<<clock()/double(CLOCKS_PER_SEC)<<endl;
}
