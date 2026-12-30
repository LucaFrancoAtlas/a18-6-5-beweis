// C++17. Rebuild the 20-block links and prove coverage of ordered starts.
// Compile: g++ -O3 -std=c++17 check2.cpp -o check2
// ./check2 ../input/allroots > previous.txt
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
void require(bool ok,const char* msg="invalid link"){ if(!ok) throw runtime_error(msg); }
int bit(int x){require(0<=x&&x<17);return 1<<x;}
int sizeOf(int x){return __builtin_popcount((unsigned)x);}
int single(int x){require(sizeOf(x)==1);return __builtin_ctz((unsigned)x);}
const int U=(1<<17)-1;
using Family=vector<int>;
using Relabel=array<int,17>;
Relabel inverse(const Relabel& p){
  Relabel q{};for(int i=0;i<17;i++)q[p[i]]=i;
  for(int i=0;i<17;i++)require(q[p[i]]==i);
  return q;
}
Family renamed(const Family& f,const Relabel& p){
  Family result;
  for(int b:f){
    int u=0;
    for(;b;b&=b-1)u|=bit(p[__builtin_ctz((unsigned)b)]);
    result.push_back(u);
  }
  sort(result.begin(),result.end()); return result;
}
bool fits(int w,const Family& f){for(int b:f)if(sizeOf(w&b)>1)return false;return true;}
void validate(const Family& f){
  Family prior;
  for(int b:f){
    require(b>0&&b<=U&&sizeOf(b)==4&&fits(b,prior));
    prior.push_back(b);
  }
}
// 0 and 1 are adjacent leaves in the missing-pair graph.
// Each column avoids the two rows listed in edges.
Family adjacent(bool cycle){
  Family f(10);
  for(int i=0;i<5;i++){f[i]=bit(0);f[5+i]=bit(1);}
  vector<pair<int,int>> edges={{0,1},{1,2},{2,3},{3,4},{4,0}};
  if(!cycle)edges={{0,1},{1,2},{2,0},{3,4},{3,4}};
  int m=2;
  for(int r=0;r<5;r++)for(int c=0;c<5;c++){
    auto [a,b]=edges[c];
    if(a!=r&&b!=r){f[r]|=bit(m);f[c+5]|=bit(m);m++;}
  }
  require(m==17);return f;
}
Family common(){
  Family f(8);
  for(int i=0;i<4;i++){f[i]=bit(15);f[i+4]=bit(16);}
  int m=0;
  for(int r=0;r<4;r++)for(int c=0;c<4;c++)if(r!=c){
    f[r]|=bit(m);f[c+4]|=bit(m);m++;
  }
  f.push_back(bit(13)|bit(14)|bit(15)|bit(16));return f;
}
using Full=set<Family>;
using Set=bitset<256>;
struct Enum {
  Family pool, chosen;
  vector<Set> neighbor;
  Full found;
  // Enumerate only maximal completions by Bron-Kerbosch pivoting.
  // Maximality is measured within the extensions of this anchor.
  void visit(Set left,Set seen){
    if(chosen.size()+left.count()<20)return;
    if(left.none()){
      if(seen.any())return;
      require(chosen.size()==20,"more than 20 blocks");
      Family f=chosen;sort(f.begin(),f.end());
      require(found.insert(f).second,"duplicate completion");
      return;
    }
    const Set both=left|seen;
    size_t pivot=both._Find_first();
    size_t best=(neighbor[pivot]&left).count();
    for(size_t j=both._Find_next(pivot);j<both.size();j=both._Find_next(j)){
      size_t n=(neighbor[j]&left).count();
      if(n>best){best=n;pivot=j;}
    }
    Set branch=left&~neighbor[pivot];
    for(size_t j=branch._Find_first();j<branch.size();j=branch._Find_next(j)){
      chosen.push_back(pool[j]);
      visit(left&neighbor[j],seen&neighbor[j]);
      chosen.pop_back();
      left.reset(j);seen.set(j);
    }
  }
  Full run(const Family& f){
    validate(f);chosen=f;
    for(int w=0;w<=U;w++)if(sizeOf(w)==4&&fits(w,f))pool.push_back(w);
    size_t n=pool.size();
    require(n<=256,"mask too small");
    Set all;neighbor.resize(n);
    for(size_t i=0;i<n;i++){
      all.set(i);
      for(size_t j=0;j<n;j++)if(sizeOf(pool[i]&pool[j])<=1)neighbor[i].set(j);
    }
    visit(all,Set{});
    cerr<<"anchor size "<<f.size()<<", candidates "<<n<<", completions "<<found.size()<<"\n";
    return found;
  }
};
int missing(const Family& f,int a){
  int hit=bit(a);
  for(int b:f)if(b&bit(a))hit|=b;
  return U^hit;
}
// Every permutation taking f to a family containing common() occurs here.
template<class Callback>
void anchors(const Family& f,Callback save){
  for(int y=0;y<17;y++)for(int z=0;z<17;z++)if(y!=z){
    int miss=missing(f,y);
    if(sizeOf(miss)!=1||miss!=missing(f,z))continue;
    int a=bit(y),b=bit(z),joint=0;
    Family rows,cols;
    for(int w:f){
      if((w&a)&&(w&b))joint=w^a^b;
      else if(w&a)rows.push_back(w);
      else if(w&b)cols.push_back(w);
    }
    require(rows.size()==4&&cols.size()==4&&sizeOf(joint)==2);
    sort(rows.begin(),rows.end());
    do{
      Relabel p{};
      int u=joint&-joint;
      p[y]=15;p[z]=16;p[single(miss)]=12;
      p[single(u)]=13;p[single(joint^u)]=14;
      Family ordered;
      for(int row:rows)for(int col:cols)if(!(row&col))ordered.push_back(col);
      require(ordered.size()==4);
      int pos=0;
      for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(i!=j){
        p[single(rows[i]&ordered[j])]=pos++;
      }
      inverse(p);save(renamed(f,p),p);
      swap(p[single(u)],p[single(joint^u)]);
      save(renamed(f,p),p);
    }while(next_permutation(rows.begin(),rows.end()));
  }
}
struct Class {
  Family f;
  vector<Relabel> group;
  int k=0,covered=0;
};
struct Label { int t; Relabel reverse; };
vector<Class> classes;
map<Family,Label> indexOf;
void classify(const Full& all){
  for(auto& f:all){
    if(indexOf.count(f))continue;
    validate(f);
    for(int w=0;w<=U;w++)if(sizeOf(w)==4)require(!fits(w,f),"link extends to 21");
    int t=int(classes.size());
    Class c;c.f=f;
    for(int j=0;j<17;j++)if(sizeOf(missing(f,j))!=1)c.k++;
    anchors(f,[&](const Family& h,const Relabel& p){
      require(all.count(h),"missing normalized image");
      auto it=indexOf.emplace(h,Label{t,inverse(p)}).first;
      require(it->second.t==t,"class overlap");
      if(h==f)c.group.push_back(p);
    });
    require(indexOf.count(f)&&!c.group.empty(),"missing identity");
    classes.push_back(c);
  }
  require(indexOf.size()==all.size());
  cerr<<"classes "<<classes.size()<<"\n";
}
void verify(const char* file){
  ifstream input(file);
  require(bool(input),"cannot open file");
  int t,b,y,count=0;
  set<pair<int,int>> seen;
  vector<array<int,3>> previous;
  for(;;){
    input>>ws;if(input.eof())break;
    require(bool(input>>t>>b>>y),"root header");
    require(seen.insert({t,b}).second,"repeated root ID");
    Family f;
    for(int j=0;j<5;j++)f.push_back(bit(16)|(7<<(3*j)));
    for(int j=0;j<15;j++){
      int w;require(bool(input>>w)&&0<w&&w<65536,"root mask");f.push_back(w);
    }
    sort(f.begin(),f.end());validate(f);
    bool identified=false;
    anchors(f,[&](const Family& h,const Relabel& p){
      if(identified)return;
      auto lab=indexOf.at(h);
      Class& c=classes[lab.t];
      Relabel q{};
      for(int i=0;i<17;i++)q[i]=lab.reverse[p[i]];
      Relabel inv=inverse(q);require(renamed(f,q)==c.f);
      // q takes FILE positions to the representative. Only earlier
      // orbits in this class have been accumulated in c.covered.
      int mask=0;
      for(int j=0;j<17;j++)if(c.covered&bit(j))mask|=bit(inv[j]);
      require((mask&bit(16))==0,"partner orbit repeated");
      require((mask&bit(15))==0,"unused neighbor in mask");
      require(sizeOf(mask)==sizeOf(c.covered),"bad preimage");
      for(int j=0;j<16;j++)if(mask&bit(j)){
        require(sizeOf(missing(f,j))==1,"bad earlier partner");
        require((c.covered&bit(q[j]))!=0,"bad orientation");
      }
      previous.push_back({t,b,mask});
      for(auto& a:c.group){
        inverse(a);require(renamed(c.f,a)==c.f);
        c.covered|=bit(a[q[16]]);
      }
      identified=true;
    });
    require(identified,"unrecognized type");count++;
  }
  int total=0;
  for(auto& c:classes){
    auto d=sizeOf(c.covered);
    cerr<<"class "<<(&c-&classes[0])+1<<", K="<<c.k<<", partners="<<d<<"\n";
    require(d>=11,"inadequate partner coverage");total+=d;
  }
  require(int(previous.size())==count,"incomplete mask list");
  for(auto& row:previous)cout<<row[0]<<" "<<row[1]<<" "<<row[2]<<"\n";
  cout.flush();require(bool(cout),"failed to write masks");
  cerr<<"OK: "<<count<<" roots, "<<total<<" partner positions covered\n";
}
int main(int argc,char** argv) try {
  require(argc==2,"usage: ./check2 allroots");
  for(bool cyc:{true,false})require(Enum().run(adjacent(cyc)).empty(),"adjacent leaves");
  Full all=Enum().run(common());
  classify(all);
  verify(argv[1]);
} catch(const exception& e){ cerr<<"FAIL: "<<e.what()<<"\n"; return 1; }
