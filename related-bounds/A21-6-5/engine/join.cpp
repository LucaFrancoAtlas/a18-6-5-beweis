#include "common.h"
vector<Entry> readpart(int side){
 vector<Entry> V;vector<Row> R(40000);
 for(int j=0;j<10;j++){
   string file="batch/"+to_string(t)+"-"+to_string(side)+"-"+to_string(j*9200);
   ifstream f(file,ios::binary);assert(f.good());
   while(f.good()){
      f.read((char*)R.data(),R.size()*sizeof(Row));assert(f.gcount()%sizeof(Row)==0);
      for(int i=0;i<f.gcount()/sizeof(Row);i++){
         auto&q=R[i];assert(is_sorted(q.begin(),q.end()));
         V.push_back({getkey(q),q});
      }
   }
   assert(f.eof());
 }
 sort(V.begin(),V.end());V.erase(unique(V.begin(),V.end()),V.end());return V;
}
struct Bits{
 U w[13]{};
 void set(int i){w[i/64]|=1ULL<<(i%64);}
 bool fits(const Bits&b)const{
   for(int i=0;i<13;i++)if(w[i]&b.w[i])return false;return true;
 }
};
Bits tri[3877];
Bits bits(const Row&q,int d){
 Bits r;
 for(int i=d;i<22;i++)for(int k=0;k<13;k++)r.w[k]|=tri[q[i]].w[k];
 return r;
}
int main(int argc,char**argv){
 assert(argc==3);readcase(argv[1]);
 vector<Entry>A=readpart(0),B;
 if(swapOK){
   B.reserve(A.size());
   for(auto&h:A){
     Row q;for(int j=0;j<22;j++)q[j]=image[g][h.q[j]];
     sort(q.begin(),q.end());
     // All images with the same least key on the left are retained.
     // Keep the images using one fixed relabelling per key.
     U best=~0ULL;int bestIndex=-1;
     for(int j=0;j<g;j++){
       Row e{};int d=0;
       while(d<6&&q[d]<firstq){e[d]=image[j][q[d]];d++;}
       sort(e.begin(),e.begin()+d);
       U key=0;for(int u=0;u<d;u++)key|=U(e[u])<<(u*10);
       if(key<best)best=key,bestIndex=j;
     }
     for(auto&k:q)k=image[bestIndex][k];
     sort(q.begin(),q.end());assert(getkey(q)==best);B.push_back({best,q});
   }
   sort(B.begin(),B.end());assert(adjacent_find(B.begin(),B.end())==B.end());
 }else B=readpart(1);
 for(int j=firstq;j<nsubset;j++){m b=subsets[j];EACH(i,b)tri[j].set(rank0[b^(1<<i)]);}
 ofstream out(argv[2],ios::binary);
 long long nA[7]={},nB[7]={},keys[7]={},same[7]={},ok[7]={},work[7]={};
 auto deg=[](const Row&r){int d=0;while(d<22&&r[d]<firstq)d++;assert(d>=4&&d<=6);return d;};
 for(auto&h:A)nA[deg(h.q)]++;
 for(auto&h:B)nB[deg(h.q)]++;
 cerr<<"sorted "<<A.size()<<" "<<B.size()<<" cpu "<<clock()/double(CLOCKS_PER_SEC)<<endl;
 vector<Bits> bucket;
 size_t j=0;
 for(size_t i=0;i<A.size();){
   U key=A[i].key;size_t e=i+1;while(e<A.size()&&A[e].key==key)e++;
   while(j<B.size()&&B[j].key<key)j++;
   if(j==B.size())break;if(B[j].key!=key){i=e;continue;}
   int d=deg(A[i].q);keys[d]++;
   size_t f=j;bucket.clear();while(f<B.size()&&B[f].key==key){bucket.push_back(bits(B[f].q,d));f++;}
   same[d]+=1LL*(e-i)*(f-j);
   for(;i<e;i++){
     auto p=bits(A[i].q,d);
     for(size_t v=j;v<f;v++)if(p.fits(bucket[v-j])){
       ok[d]++;
       out.write((char*)&A[i].q,sizeof(Row));out.write((char*)&B[v].q,sizeof(Row));
     }
   }
   j=f;
 }
 out.close();assert(out);
 for(int d=4;d<=6;d++)cout<<t<<" "<<d<<" "<<nA[d]<<" "<<nB[d]<<" "<<keys[d]<<" "<<same[d]<<" "<<ok[d]<<endl;
 cerr<<"cpu "<<clock()/double(CLOCKS_PER_SEC)<<endl;
}
