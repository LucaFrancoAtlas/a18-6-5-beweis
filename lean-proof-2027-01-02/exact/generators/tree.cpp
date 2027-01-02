// search tree for the second family; every leaf gets an integer certificate. Output is untrusted data.
#include "mc.hpp"
#include "Highs.h"
typedef bitset<320> B;
int cls;vector<int>F;const int com[5]={7,7<<3,7<<6,7<<9,7<<12};
vector<int>V,P;vector<B>inp,conf;int n,np;Highs hs;MC mc;
const int HA=12;
struct Leaf{int kind;vector<int>X;vector<pair<int,int>>w;int h;};
string code;vector<Leaf>leaves;long long lps=0,intfail=0,bfail=0,nodes=0;double tl;clock_t t0;
bool solveLP(const vector<double>&lo,const vector<double>&up,double&v){static vector<int>ix;if(ix.empty()){ix.resize(n);iota(ix.begin(),ix.end(),0);}
 hs.changeColsBounds(n,ix.data(),lo.data(),up.data());hs.run();lps++;v=-hs.getInfo().objective_function_value;return true;}
vector<array<int,10>>rowsof; // 6 pairs + 4 points
bool certA(const B&X,const B&U,vector<pair<int,int>>&out){
 const auto&d=hs.getSolution().row_dual;int m=np+16;B need=X|U;
 for(int h:{6,12,10,8,14,9,7}){ // fields hold 0..7
  vector<int>w(m);for(int i=0;i<m;i++)w[i]=min(15,max(0,(int)floor(-d[i]*h+0.5)));
  auto cost=[&]{int c=0;for(int i=0;i<m;i++)c+=w[i]*(i<np?1:4);return c;};
  vector<int>val(n);auto rec=[&]{for(int g=0;g<n;g++){int s=0;for(int r:rowsof[g])s+=w[r];val[g]=s;}};rec();
  for(int it=0;it<400;it++){vector<int>def(m,0);int any=0;for(int g=0;g<n;g++)if(need[g]&&val[g]<h){any=1;for(int r:rowsof[g])def[r]++;}
   if(!any)break;int b=-1;double bs=-1;for(int i=0;i<m;i++)if(w[i]<15&&def[i]){double s=double(def[i])/(i<np?1:4);if(s>bs)bs=s,b=i;}if(b<0)return false;w[b]++;rec();}
  for(int pass=0;pass<2;pass++)for(int i=m-1;i>=0;i--)while(w[i]>0){bool ok=true;for(int g=0;g<n&&ok;g++)if(need[g]&&val[g]<=h){for(int r:rowsof[g])if(r==i)ok=false;}if(!ok)break;w[i]--;rec();}
  bool ok=true;for(int g=0;g<n;g++)if(need[g]&&val[g]<h)ok=false;
  if(ok&&cost()<=15*h-1){out.clear();for(int i=0;i<m;i++)if(w[i])out.push_back({i,w[i]});out.push_back({-1,h});return true;}
 }
 return false;}
vector<char>usedid;
bool visit(const B&X,const B&U,int k){
 if(double(clock()-t0)/CLOCKS_PER_SEC>tl)return false;
 nodes++;vector<double>lo(n),up(n);for(int g=0;g<n;g++)lo[g]=X[g],up[g]=X[g]||U[g];double v;solveLP(lo,up,v);
 if(v<14.9999){vector<pair<int,int>>o;if(certA(X,U,o)){Leaf l;l.kind=0;l.w=o;l.h=o.back().second;l.w.pop_back();leaves.push_back(l);code.push_back(0);return true;}intfail++;}
 if(k==0){Leaf l;l.kind=1;for(int g=0;g<n;g++)if(X[g])l.X.push_back(g);leaves.push_back(l);code.push_back(1);return true;}
 const auto&x=hs.getSolution().col_value;int b=-1;double bk=1e9;
 for(int p=0;p<np;p++){if((inp[p]&X).any())continue;B o=inp[p]&U;int c=o.count();if(!c)continue;double t=0;for(int g=0;g<n;g++)if(o[g])t+=x[g];double key=c+(t>.999?0:10*t);if(key<bk)bk=key,b=p;}
 if(b<0){ // nothing left: LP<15 but no certificate would be a bug
  fprintf(stderr,"stuck\n");exit(1);}
 code.push_back(char(2+b));B o=inp[b]&U;
 for(int g=0;g<n;g++)if(o[g]){B X2=X;X2[g]=1;if(!visit(X2,U&~conf[g],k-1))return false;}
 return visit(X,U&~inp[b],k);}
int main(int ac,char**av){cls=atoi(av[1]);tl=atof(av[2]);ifstream f("classes.txt");string s;for(int i=0;i<=cls;i++)getline(f,s);stringstream ss(s);int x;while(ss>>x)F.push_back(x);
 for(int w=0;w<65536;w++)if(pc(w)==4){bool ok=1;for(int c:com)if(pc(w&c)>1)ok=0;for(int l:F)if(pc(w&l)>2)ok=0;if(ok)V.push_back(w);}n=V.size();
 for(int w=0;w<65536;w++)if(pc(w)==2){bool ok=1;for(int c:com)if((w&c)==w)ok=0;if(ok)P.push_back(w);}np=P.size();
 conf.resize(n);inp.resize(np);rowsof.resize(n);for(int i=0;i<n;i++){int z=0;for(int p=0;p<np;p++)if((V[i]&P[p])==P[p])inp[p][i]=1,rowsof[i][z++]=p;for(int q=0;q<16;q++)if(V[i]>>q&1)rowsof[i][z++]=np+q;for(int j=0;j<n;j++)if(pc(V[i]&V[j])>1)conf[i][j]=1;}
 HighsModel M;auto&lp=M.lp_;lp.num_col_=n;lp.num_row_=np+16;lp.col_cost_.assign(n,-1);lp.col_lower_.assign(n,0);lp.col_upper_.assign(n,1);lp.row_lower_.assign(np+16,-kHighsInf);lp.row_upper_.assign(np,1);lp.row_upper_.resize(np+16,4);
 lp.a_matrix_.format_=MatrixFormat::kColwise;lp.a_matrix_.start_={0};for(int i=0;i<n;i++){for(int r:rowsof[i])lp.a_matrix_.index_.push_back(r),lp.a_matrix_.value_.push_back(1);lp.a_matrix_.start_.push_back(lp.a_matrix_.index_.size());}
 hs.setOptionValue("output_flag",false);hs.setOptionValue("threads",1);hs.setOptionValue("presolve","off");hs.passModel(M);
 B X,U;for(int i=0;i<n;i++)U[i]=1;t0=clock();bool done=visit(X,U,15);double tt=double(clock()-t0)/CLOCKS_PER_SEC;
 long long a=0,bb=0;for(auto&l:leaves)l.kind?bb++:a++;map<int,int>hh;for(auto&l:leaves)if(!l.kind)hh[l.h]++;
 printf("cls %d done %d nodes %lld A %lld B %lld intfail %lld lps %lld sec %.0f |",cls,done,nodes,a,bb,intfail,lps,tt);for(auto&p:hh)printf(" h%d:%d",p.first,p.second);puts("");
 if(done){char nm[100];sprintf(nm,"tree/%02d.bin",cls);FILE*o=fopen(nm,"wb");unsigned u=code.size();fwrite(&u,4,1,o);fwrite(code.data(),1,u,o);
  for(auto&l:leaves)if(!l.kind){unsigned char c=l.w.size(),h=l.h;fwrite(&h,1,1,o);fwrite(&c,1,1,o);for(auto&p:l.w){unsigned char z[2]={(unsigned char)p.first,(unsigned char)p.second};fwrite(z,1,2,o);}}fclose(o);}
}
