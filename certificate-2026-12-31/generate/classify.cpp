// Classify all families F of 15 four-subsets of {0..15}, pairwise meeting in <=1 point,
// each meeting every group {0,1,2},...,{12,13,14} in <=1 point, up to the group S3 wr S5.
#include <bits/stdc++.h>
using namespace std; typedef unsigned u; typedef bitset<675> B; typedef array<unsigned short,15> Fam;
vector<u> blk; B thru[16], comp[675];
struct Enum{ vector<Fam>* out; vector<u> cur; unsigned long long nodes=0;
 // p: point being completed (-1 = choose), c: blocks at p so far
 void rec(B avail,u done,int p,int minidx,int budget){ nodes++;
  if(p<0){ if(cur.size()==15){Fam f; for(int i=0;i<15;i++)f[i]=cur[i]; sort(f.begin(),f.end()); out->push_back(f);return;}
   int best=1e9; for(int q=0;q<16;q++) if(!(done>>q&1)){int c=(avail&thru[q]).count(); if(c<best){best=c;p=q;}}
   if(p<0) return; minidx=0; }
  int deg=0; for(u b:cur) deg+=b>>p&1; int cap=p==15?5:4;
  B a=avail&thru[p];
  if(deg<cap) for(size_t i=a._Find_first();i<675;i=a._Find_next(i)) if((int)i>=minidx){ cur.push_back(blk[i]); rec(avail&comp[i],done,p,i+1,budget); cur.pop_back(); }
  int nb=budget-(cap-deg); if(nb>=0) rec(avail&~thru[p],done|1u<<p,-1,0,nb);
 }};
int main(){
 for(u m=0;m<65536;m++){ if(__builtin_popcount(m)!=4)continue; bool ok=1; for(int g=0;g<5;g++) ok&=__builtin_popcount(m>>(3*g)&7)<=1; if(ok)blk.push_back(m);} assert(blk.size()==675);
 for(int i=0;i<675;i++){for(int q=0;q<16;q++)if(blk[i]>>q&1)thru[q][i]=1; for(int j=0;j<675;j++)if(i!=j&&__builtin_popcount(blk[i]&blk[j])<=1)comp[i][j]=1;}
 // group elements as point permutations
 vector<array<unsigned char,16>> G; int s3[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}}; int g5[5]={0,1,2,3,4};
 do for(int c=0;c<7776;c++){array<unsigned char,16>a;int x=c;for(int g=0;g<5;g++){int s=x%6;x/=6;for(int k=0;k<3;k++)a[3*g+k]=3*g5[g]+s3[s][k];}a[15]=15;G.push_back(a);} while(next_permutation(g5,g5+5));
 fprintf(stderr,"group %zu\n",G.size());
 auto img=[&](const array<unsigned char,16>&g,u m){u r=0;for(;m;m&=m-1)r|=1u<<g[__builtin_ctz(m)];return r;};
 // stars of size 4 at point 0
 typedef array<u,4> S; set<S> stars; vector<int> t0; for(int i=0;i<675;i++)if(blk[i]&1)t0.push_back(i);
 for(int a:t0)for(int b:t0)if(b>a&&comp[a][b])for(int c:t0)if(c>b&&comp[a][c]&&comp[b][c])for(int d:t0)if(d>c&&comp[a][d]&&comp[b][d]&&comp[c][d])stars.insert({blk[a],blk[b],blk[c],blk[d]});
 fprintf(stderr,"stars at 0: %zu\n",stars.size());
 vector<S> reps; {set<S> left=stars; while(left.size()){S r=*left.begin();reps.push_back(r);for(auto&g:G)if(g[0]==0){S t;for(int i=0;i<4;i++)t[i]=img(g,r[i]);sort(t.begin(),t.end());left.erase(t);}}}
 fprintf(stderr,"star orbits %zu\n",reps.size());
 // all families containing a representative star (point 0 has degree 4)
 set<Fam> pool; 
 for(auto&r:reps){ vector<Fam> o; Enum e; e.out=&o; B av; av.set(); for(u b:r){e.cur.push_back(b); int i=lower_bound(blk.begin(),blk.end(),b)-blk.begin(); av&=comp[i];} av&=~thru[0]; e.rec(av,1,-1,0,5); 
  fprintf(stderr,"star rep: %zu families, %llu nodes\n",o.size(),e.nodes); for(auto&f:o){ if(!pool.insert(f).second){fprintf(stderr,"DUP\n");return 1;} } }
 // orbits
 size_t total=pool.size(); vector<pair<Fam,size_t>> cls; 
 while(pool.size()){ Fam f=*pool.begin(); size_t removed=0,stab=0; set<S> rs(reps.begin(),reps.end()); 
  for(auto&g:G){ // image contains rep star at 0?  p=g^-1(0)
   int p=0; while(g[p]!=0)p++; S t; int n=0; for(auto b:f) if(b>>p&1){ if(n<4)t[n]=img(g,b); n++;} if(n!=4)continue; sort(t.begin(),t.end()); if(!rs.count(t))continue;
   Fam h; for(int i=0;i<15;i++)h[i]=img(g,f[i]); sort(h.begin(),h.end()); if(h==f)stab++; removed+=pool.erase(h)?1:0; if(false)break; }
  cls.push_back({f,stab}); }
 unsigned long long lab=0; for(auto&c:cls)lab+=933120/c.second;
 fprintf(stderr,"anchored families %zu classes %zu labelled families %llu\n",total,cls.size(),lab);
 for(auto&c:cls){for(auto b:c.first)printf("%u ",b);printf("%zu\n",c.second);}
}
