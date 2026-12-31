// Untrusted generator: for class file line c, enumerate all partner families G and partition the
// remaining candidate words into <=34 groups of pairwise conflicting words. Output: cert bytes.
#include <bits/stdc++.h>
using namespace std; typedef unsigned u; typedef bitset<675> B; typedef array<unsigned short,15> Fam;
vector<u> blk; B thru[16], comp[675]; vector<u> W; 
struct Enum{ vector<Fam>* out; vector<u> cur;
 void rec(B avail,u done,int p,int minidx,int budget){
  if(p<0){ if(cur.size()==15){Fam f; for(int i=0;i<15;i++)f[i]=cur[i]; sort(f.begin(),f.end()); out->push_back(f);return;}
   int best=1e9; for(int q=0;q<16;q++) if(!(done>>q&1)){int c=(avail&thru[q]).count(); if(c<best){best=c;p=q;}}
   if(p<0) return; minidx=0; }
  int deg=0; for(u b:cur) deg+=b>>p&1; int cap=p==15?5:4; B a=avail&thru[p];
  if(deg<cap) for(size_t i=a._Find_first();i<675;i=a._Find_next(i)) if((int)i>=minidx){ cur.push_back(blk[i]); rec(avail&comp[i],done,p,i+1,budget); cur.pop_back(); }
  int nb=budget-(cap-deg); if(nb>=0) rec(avail&~thru[p],done|1u<<p,-1,0,nb);
 }};
mt19937 rng(1);
int n; u P[4368]; vector<vector<int>> nb; // nb: compatible neighbours (must differ in colour)
vector<vector<char>> M; vector<int> col;
bool tabu(int k,long iters){ // col initial 0..k-1
 vector<vector<int>> g(n,vector<int>(k,0)); int E=0; for(int i=0;i<n;i++)for(int j:nb[i]){g[i][col[j]]++; if(j>i&&col[i]==col[j])E++;}
 vector<vector<long>> tb(n,vector<long>(k,0)); int bestE=E;
 for(long it=1;it<=iters&&E;it++){ int bd=1e9,bi=-1,bc=-1,cnt=0; for(int i=0;i<n;i++)if(g[i][col[i]]){int*gi=g[i].data();int c0=gi[col[i]];for(int c=0;c<k;c++)if(c!=col[i]){int d=gi[c]-c0; if(tb[i][c]>it&&E+d>=bestE)continue; if(d<bd){bd=d;cnt=1;bi=i;bc=c;}else if(d==bd&&rng()%++cnt==0){bi=i;bc=c;}}}
  if(bi<0)continue; int o=col[bi]; int confl=0; E+=bd; if(E<bestE)bestE=E; for(int j:nb[bi]){g[j][o]--;g[j][bc]++;} col[bi]=bc; tb[bi][o]=it+rng()%10+(long)(0.6*E*2); }
 return E==0; }
int dsatur(){ // randomized; returns colours used
 vector<bitset<128>> s(n); vector<int> sat(n,0),d(n); col.assign(n,-1); int used=0; for(int i=0;i<n;i++)d[i]=nb[i].size();
 for(int t=0;t<n;t++){int b=-1; long bs=-1; for(int i=0;i<n;i++)if(col[i]<0){long v=((long)sat[i]<<30)+((long)d[i]<<12)+(rng()&4095); if(v>bs){bs=v;b=i;}} int c=0; while(c<127&&s[b][c])c++; col[b]=c; used=max(used,c+1); for(int j:nb[b])if(col[j]<0&&!s[j][c]){s[j][c]=1;sat[j]++;}else if(col[j]<0)d[j]--; }
 return used; }
int main(int argc,char**argv){
 int part=atoi(argv[1]),parts=atoi(argv[2]); int only=argc>3?atoi(argv[3]):-1; long cap=argc>4?atol(argv[4]):1000000000;
 for(u m=0;m<65536;m++){ if(__builtin_popcount(m)==5)W.push_back(m); if(__builtin_popcount(m)!=4)continue; bool ok=1; for(int g=0;g<5;g++) ok&=__builtin_popcount(m>>(3*g)&7)<=1; if(ok)blk.push_back(m);}
 for(int i=0;i<675;i++){for(int q=0;q<16;q++)if(blk[i]>>q&1)thru[q][i]=1; for(int j=0;j<675;j++)if(i!=j&&__builtin_popcount(blk[i]&blk[j])<=1)comp[i][j]=1;}
 ifstream in("classes.txt"); string line; int c=-1; while(getline(in,line)){ c++; if(only>=0?c!=only:c%parts!=part)continue; istringstream ss(line); vector<u> F(15); for(auto&x:F)ss>>x;
  B av; for(int i=0;i<675;i++){bool ok=1;for(u f:F)ok&=__builtin_popcount(f&blk[i])<=2; av[i]=ok;}
  vector<Fam> gs; Enum e; e.out=&gs; e.rec(av,0,-1,0,5); sort(gs.begin(),gs.end()); size_t N=gs.size(); if(adjacent_find(gs.begin(),gs.end())!=gs.end()){puts("DUP");return 1;}
  if((long)gs.size()>cap){shuffle(gs.begin(),gs.end(),rng);gs.resize(cap);}
  vector<u> W1; for(u w:W){bool ok=1; for(u f:F)ok&=__builtin_popcount(f&w)<=2; for(int g=0;g<5;g++)ok&=(w>>(3*g)&7)!=7; if(ok)W1.push_back(w);}
  char fn[64]; sprintf(fn,"cert2/%02d.bin",c); FILE*fo=fopen(fn,"wb"); auto t0=chrono::steady_clock::now(); int hard=0,easy=0,maxn=0; vector<int> hist(64); vector<size_t> bad;
  for(size_t q=0;q<gs.size();q++){ n=0; for(u w:W1){bool ok=1; for(auto g:gs[q])if(__builtin_popcount(g&w)>2){ok=0;break;} if(ok)P[n++]=w;} maxn=max(maxn,n);
   nb.assign(n,{}); for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(__builtin_popcount(P[i]&P[j])<3){nb[i].push_back(j);nb[j].push_back(i);}
   bool ok=false; for(int t=0;t<3&&!ok;t++) ok=dsatur()<=34; if(ok)easy++;
   for(int t=0;t<14&&!ok;t++){ dsatur(); for(int&x:col)if(x>=34)x=rng()%34; ok=tabu(34,2000L<<min(t,5)); }
   if(!ok){hard++; bad.push_back(q); unsigned char z=255; fwrite(&z,1,1,fo); continue;}
   int used=0; for(int x:col)used=max(used,x+1); hist[used]++; vector<unsigned char> o(n); for(int i=0;i<n;i++)o[i]=col[i]; fwrite(o.data(),1,n,fo); }
  fclose(fo); printf("class %d links %zu done %zu easy %d hard %d maxpool %d sec %.1f\n",c,N,gs.size(),easy,hard,maxn,chrono::duration<double>(chrono::steady_clock::now()-t0).count()); if(bad.size()){printf(" HARD");for(size_t i=0;i<bad.size();i++){printf(" %zu",bad[i]);} puts("");} fflush(stdout);} }
