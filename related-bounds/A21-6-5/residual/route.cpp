#include "grid.h"
using word=uint16_t;
word code[1<<18];
struct Query{m t,y,z,index;array<word,42> q;};
static_assert(sizeof(Query)==100);
int main(int argc,char**argv){
 assert(argc==4);
 int n=0;for(int e:{3,4})for(m i=1;i<=points;i++)if(pc(i)==e)code[i]=++n;
 assert(n==3876);
 int start=atoi(argv[1]),step=atoi(argv[2]);string dir=argv[3];
 map<U,ofstream> W;map<U,long long>D;
 for(int t=start;t<71;t+=step)if(t!=29){
    ifstream f("r"+to_string(t),ios::binary);assert(f.good());
    m record[55];int index=0;
    while(f.read((char*)record,sizeof(record))){
       m x=20,y=record[1],z=record[2];
       assert(record[0]==t&&y<20&&z<20&&y!=z);
       m pos[21];int u=0;
       for(m v=0;v<20;v++)if(v!=y&&v!=z)pos[v]=u++;
       m rest[42];int k=0;Part P;
       for(int j=3;j<55;j++){
          m b=record[j];assert(pc(b)==5&&b<1<<21&&(((b>>x)|(b>>y))&1));
          m a=0;EACH(i,b)if(i!=x&&i!=y&&i!=z)a|=1u<<pos[i];
          if(b>>z&1)P.add(a,(b>>y)&1);
          else{assert(k<42);rest[k++]=a;}
       }
       assert(k==52-P.a-P.b);
       Canon c(P);perm p=inverse(c.numbering);Query R{m(t),y,z,m(index++),{}};
       for(int i=0;i<k;i++){m q=mapset(rest[i],p);R.q[i]=code[q];assert(R.q[i]);}
       if(!D[c.key]++)W[c.key].open(dir+"/"+to_string(c.key)+"-"+to_string(start),ios::binary);
       W[c.key].write((char*)&R,sizeof(R));
    }
    assert(f.eof()&&f.gcount()==0);
    cerr<<"type "<<t<<" records "<<index<<" cpu "<<clock()/double(CLOCKS_PER_SEC)<<endl;
 }
 for(auto&[key,stream]:W){stream.close();assert(stream);cout<<key<<" "<<start<<" "<<D[key]<<endl;}
}
