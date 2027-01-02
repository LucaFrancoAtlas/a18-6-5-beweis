// certificates for all complete second families of one class. Untrusted output.
#include "mc.hpp"
#include "Highs.h"
struct W:MC{
 vector<int>need,wt,cv,gain,w,tabu,sl,used;vector<char>allow;int tot,unc;Highs hs;long long lpn=0;
 void setup(){need.assign(ns,0);wt.assign(ns,1);cv.assign(ns,0);w.assign(nc,0);tabu.assign(nc,0);used.assign(nc,0);gain.assign(nc,0);allow.assign(nc,1);hs.setOptionValue("output_flag",false);hs.setOptionValue("threads",1);}
 bool go(const vector<int>&pool,int h,int lim,int maxit,vector<pair<int,int>>&out,int maxw){
  fill(need.begin(),need.end(),0);fill(wt.begin(),wt.end(),0);fill(cv.begin(),cv.end(),0);fill(gain.begin(),gain.end(),0);fill(tabu.begin(),tabu.end(),0);
  sl.clear();tot=0;for(int j:pool)need[j]=h,wt[j]=1;
  for(int c=0;c<nc;c++){if(!allow[c])w[c]=0;if(w[c]>maxw)w[c]=maxw;if(w[c]){sl.push_back(c);tot+=w[c];for(int j:mem[c])cv[j]+=w[c];}}
  unc=0;for(int j:pool)if(cv[j]<h){unc++;for(int c:by[j])gain[c]++;}
  auto add=[&](int c){if(w[c]++==0)sl.push_back(c);tot++;for(int j:mem[c]){cv[j]++;if(need[j]&&cv[j]==h){unc--;for(int d:by[j])gain[d]-=wt[j];}}};
  auto rem=[&](int c){if(--w[c]==0)sl.erase(find(sl.begin(),sl.end(),c));tot--;for(int j:mem[c]){if(need[j]&&cv[j]==h){unc++;for(int d:by[j])gain[d]+=wt[j];}cv[j]--;}};
  auto loss=[&](int c){int l=0;for(int j:mem[c])if(need[j]&&cv[j]<=h)l+=wt[j];return l;};
  auto drop=[&](int it){int b=-1,bl=1<<30;for(int c:sl)if(tabu[c]<it){int l=loss(c);if(l<bl||(l==bl&&used[c]<used[b]))bl=l,b=c;}if(b<0)b=sl[rng()%sl.size()];rem(b);return b;};
  while(tot>lim)drop(1);
  for(int it=1;unc&&it<maxit;it++){iters++;int guard=0;
   while(tot<lim&&unc&&guard++<1000){int j;do j=pool[rng()%pool.size()];while(cv[j]>=h);int a=-1;for(int c:by[j])if(allow[c]&&w[c]<maxw&&(a<0||(tabu[c]<it)>(tabu[a]<it)||((tabu[c]<it)==(tabu[a]<it)&&(gain[c]>gain[a]||(gain[c]==gain[a]&&used[c]>used[a])))))a=c;if(a<0)return false;add(a);tabu[a]=max(tabu[a],it+1);}
   if(!unc)break;
   for(int q:pool)if(cv[q]<h){wt[q]++;for(int c:by[q])gain[c]++;}
   int b=drop(it);tabu[b]=it+3;if(unc&&(rng()&1)&&sl.size()>1){b=drop(it);tabu[b]=it+3;}
  }
  if(unc)return false;
  for(size_t i=0;i<sl.size();){int c=sl[i];bool ok=true;for(int j:mem[c])if(need[j]&&cv[j]<=h)ok=false;if(ok){int z=w[c];rem(c);if(z>1)continue;}else i++;}
  out.clear();for(int c:sl)out.push_back({c,w[c]});return true;}
 double lp(const vector<int>&pool,vector<double>&y){lpn++;vector<int>row(ns,-1);int m=0;for(int j:pool)row[j]=m++;HighsModel M;auto&l=M.lp_;vector<int>ids;l.a_matrix_.format_=MatrixFormat::kColwise;l.a_matrix_.start_={0};
  for(int c=0;c<nc;c++){if(!allow[c])continue;int k=0;for(int j:mem[c])if(row[j]>=0)l.a_matrix_.index_.push_back(row[j]),l.a_matrix_.value_.push_back(1),k++;if(!k)continue;ids.push_back(c);l.a_matrix_.start_.push_back(l.a_matrix_.index_.size());}
  l.num_col_=ids.size();l.num_row_=m;l.col_cost_.assign(ids.size(),1);l.col_lower_.assign(ids.size(),0);l.col_upper_.assign(ids.size(),kHighsInf);l.row_lower_.assign(m,1);l.row_upper_.assign(m,kHighsInf);
  hs.passModel(M);hs.run();y.assign(nc,0);for(size_t i=0;i<ids.size();i++)y[ids[i]]=hs.getSolution().col_value[i];return hs.getInfo().objective_function_value;}
 int mip(const vector<int>&pool,vector<pair<int,int>>&out){ // last resort: exact integer search
  for(int h:{4,5,6,7,8,9,10,12,15}){vector<int>row(ns,-1);int m=0;for(int j:pool)row[j]=m++;HighsModel M;auto&l=M.lp_;vector<int>ids;l.a_matrix_.format_=MatrixFormat::kColwise;l.a_matrix_.start_={0};
   for(int c=0;c<nc;c++){int k=0;for(int j:mem[c])if(row[j]>=0)l.a_matrix_.index_.push_back(row[j]),l.a_matrix_.value_.push_back(1),k++;if(!k)continue;ids.push_back(c);l.a_matrix_.start_.push_back(l.a_matrix_.index_.size());}
   int n=ids.size();l.num_col_=n;l.num_row_=m;l.col_cost_.assign(n,1);l.col_lower_.assign(n,0);l.col_upper_.assign(n,3);l.row_lower_.assign(m,h);l.row_upper_.assign(m,kHighsInf);l.integrality_.assign(n,HighsVarType::kInteger);
   Highs g;g.setOptionValue("output_flag",false);g.setOptionValue("threads",1);g.setOptionValue("time_limit",120.0);g.setOptionValue("objective_target",35.0*h-1);g.passModel(M);g.run();
   auto&sv=g.getSolution();if(sv.value_valid&&g.getInfo().objective_function_value<35*h-0.5){out.clear();for(int i=0;i<n;i++){int z=(int)floor(sv.col_value[i]+0.5);if(z)out.push_back({ids[i],z});}
    vector<int>cv2(ns,0);int t=0;for(auto&q:out){t+=q.second;for(int j:mem[q.first])cv2[j]+=q.second;}bool ok=t<=35*h-1;for(int j:pool)if(cv2[j]<h)ok=false;printf("mip h %d cost %d ok %d\n",h,t,ok);if(ok)return h;}}
  return -1;}
 int solveRow(const vector<int>&pool,vector<pair<int,int>>&out,int eff){
  vector<int>sv=w;if(go(pool,2,69,eff,out,2))return 2;
  w=sv;if(go(pool,3,104,eff/2,out,3))return 3;
  vector<double>y;double v=lp(pool,y);if(v>34.9999){w=sv;return 0;}
  for(int h:{2,3,4,5,6})for(int r=0;r<2;r++){for(int c=0;c<nc;c++)w[c]=min(3,(int)floor(y[c]*h+(r?0.5:0.25)));if(go(pool,h,35*h-1,eff,out,3))return h;}
  w=sv;return -1;}
};
int main(int ac,char**av){int cls=atoi(av[1]);long maxr=atol(av[2]);ifstream f("classes.txt");string s;for(int i=0;i<=cls;i++)getline(f,s);stringstream ss(s);vector<int>L;int x;while(ss>>x)L.push_back(x);for(int i=0;i<5;i++)L.push_back(7<<(3*i));
 vector<int>S,V;for(int w=0;w<65536;w++){bool ok=1;for(int l:L)if(pc(w&l)>2)ok=0;if(pc(w)==5&&ok)S.push_back(w);if(pc(w)==4&&ok){for(int i=0;i<5;i++)if(pc(w&(7<<(3*i)))>1)ok=0;if(ok)V.push_back(w);}}
 vector<int>P;for(int w=0;w<65536;w++)if(pc(w)==2){bool ok=1;for(int i=0;i<5;i++)if((w&(7<<(3*i)))==w)ok=0;if(ok)P.push_back(w);}
 // replay tree to list complete families in leaf order
 char nm[200];sprintf(nm,"tree/%02d.bin",cls);FILE*fp=fopen(nm,"rb");unsigned u;if(fread(&u,4,1,fp)!=1)return 1;vector<unsigned char>code(u);if(fread(code.data(),1,u,fp)!=u)return 1;fclose(fp);
 struct N{vector<int>X;vector<int>skip;};vector<vector<int>>rows;vector<N>st;st.push_back({});
 for(unsigned char t:code){N m=st.back();st.pop_back();if(t==0)continue;if(t==1){rows.push_back(m.X);continue;}int p=P[t-2];N z=m;z.skip.push_back(p);st.push_back(z);
  vector<int>o;for(int g:V)if((g&p)==p){bool ok=1;for(int q:m.X)if(pc(q&g)>1)ok=0;for(int q:m.skip)if((q&g)==q)ok=0;if(ok)o.push_back(g);}
  for(int i=o.size()-1;i>=0;i--){N y=m;y.X.push_back(o[i]);st.push_back(y);}}
 long R=min((long)rows.size(),maxr);W m;m.init(S);m.setup();clock_t t0=clock();
 auto poolof=[&](const vector<int>&X){vector<int>p;for(int j=0;j<m.ns;j++){bool o=1;for(int g:X)if(pc(S[j]&g)>2){o=0;break;}if(o)p.push_back(j);}return p;};
 vector<vector<pair<int,int>>>sol(R);vector<int>hh(R);long fail=0;map<int,int>H;
 long stepp=max(1L,R/1500);
 for(long i=0;i<R;i+=stepp){vector<pair<int,int>>o;if(m.solveRow(poolof(rows[i]),o,3000)>0)for(auto&q:o)m.used[q.first]++;}
 {vector<int>a(m.nc);iota(a.begin(),a.end(),0);stable_sort(a.begin(),a.end(),[&](int p,int q){return m.used[p]>m.used[q];});int K=min(1300,m.nc);fill(m.allow.begin(),m.allow.end(),0);for(int i=0;i<K;i++)m.allow[a[i]]=1;for(int c=0;c<m.nc;c++)if(!m.allow[c])m.used[c]=0;}
 double t1=double(clock()-t0)/CLOCKS_PER_SEC;vector<long>bad;
 for(long i=0;i<R;i++){hh[i]=m.solveRow(poolof(rows[i]),sol[i],2000);if(hh[i]<=0)bad.push_back(i);H[hh[i]]++;}
 double t2=double(clock()-t0)/CLOCKS_PER_SEC;fill(m.allow.begin(),m.allow.end(),1);
 for(long i:bad){hh[i]=m.solveRow(poolof(rows[i]),sol[i],2000);if(hh[i]<=0)hh[i]=m.solveRow(poolof(rows[i]),sol[i],8000);if(hh[i]<=0)hh[i]=m.mip(poolof(rows[i]),sol[i]);if(hh[i]<=0){hh[i]=0;sol[i].clear();fail++;}}
 vector<int>um(m.nc,0);double ids=0;for(auto&o:sol)for(auto&q:o)um[q.first]++,ids++;int D=0;for(int c=0;c<m.nc;c++)D+=um[c]>0;
 printf("cls %d rows %ld of %zu D %d ids/row %.1f bad1 %zu fail %ld lps %lld sec %.0f %.0f %.0f |",cls,R,rows.size(),D,ids/R,bad.size(),fail,m.lpn,t1,t2,double(clock()-t0)/CLOCKS_PER_SEC);for(auto&p:H)printf(" h%d:%d",p.first,p.second);puts("");
 if(R==(long)rows.size()){sprintf(nm,"bcert/%02d.bin",cls);FILE*o=fopen(nm,"wb");vector<int>ix(m.nc,-1);int d=0;vector<unsigned short>dict;int d3=0;for(int c=0;c<m.nc;c++)if(um[c]){ix[c]=d++;dict.push_back(m.C[c]);if(pc(m.C[c])==3)d3++;}
  unsigned hd[3]={(unsigned)d,(unsigned)d3,(unsigned)R};fwrite(hd,4,3,o);fwrite(dict.data(),2,d,o);for(long i=0;i<R;i++){unsigned char a[2]={(unsigned char)hh[i],(unsigned char)sol[i].size()};fwrite(a,1,2,o);for(auto&q:sol[i]){unsigned short z=ix[q.first]|(q.second<<14);fwrite(&z,2,1,o);}}fclose(o);}
}
