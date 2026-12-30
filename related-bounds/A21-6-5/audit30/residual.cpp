#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using namespace std;
using Row=array<int,44>;
int PC(int x){return __builtin_popcount(x);}
constexpr int x=20;
int bit(int i){return 1<<i;}

// Construct classes of mutually conflicting blocks. No recursion.
int bound(vector<int> const &V) {
    vector<vector<int>> colors;
    for(int b:V) {
        size_t j=0;
        for(;j<colors.size();++j) {
            bool add=true;
            for(int c:colors[j]) if(PC(b&c)<=2){add=false;break;}
            if(add)break;
        }
        if(j==colors.size()) colors.emplace_back();
        colors[j].push_back(b);
    }
    return colors.size();
}
int main(int argc,char **argv){
    assert(argc==3);
    const string src=argv[1],base=argv[2];
    ifstream links(base+"/full21/links.txt");
    int n=0;
    cout<<"type degree pairs minCandidates maxCandidates sumCandidates maxPositions maxOrder\n";
    for(int t=0;t<5;t++){
        const string id=to_string(t);
        ifstream cases(src+"/case"+id);
        int typ,y,z;
        cases>>typ>>y>>z;
        assert(cases&&typ==t&&y>=0&&y<10&&z==y+10);
        int rest=(1<<20)-1-bit(y)-bit(z);
        vector<int> L(30,bit(x)),dict(1),allowed;
        for(int &b:L){
            for(int i=0,v;i<4;i++){links>>v;assert(links&&0<=v&&v<20);b|=bit(v);}
            assert(PC(b)==5&&PC(b&rest)>=3);
        }
        for(int size=3;size<=5;size++){
            for(int b=rest;b;b=(b-1)&rest){
                if(PC(b)!=size)continue;
                if(size<5)dict.push_back(b);
                else if(all_of(L.begin(),L.end(),[&](int a){return PC(a&b)<=2;}))allowed.push_back(b);
            }
        }
        assert(dict.size()==3877&&allowed.size()==1926);
        for(int k: {3,4})reverse(dict.begin()+(k==3?1:817),dict.begin()+(k==3?817:3877));
        ifstream pairs(src+"/pairs"+id,ios::binary);
        assert(pairs);
        int freq[7]{},hi[7]{},lo[7]{},visits[7]{},pass[7]{};
        long long sums[7]{};
        vector<Row> records;
        array<unsigned char,88> buf;
        vector<int> F,available,S;
        while(pairs.read(reinterpret_cast<char*>(buf.data()),buf.size())) {
            Row row;
            for(int i=0;i<44;i++) {
                row[i]=buf[i*2]+256*buf[i*2+1];
                assert(row[i]>0&&row[i]<int(dict.size()));
                if(i%22)assert(row[i-1]<row[i]);
            }
            records.push_back(row);
            int d=count_if(row.begin(),row.begin()+22,[](int b){return b<817;});
            assert(4<=d&&d<=6);
            F=L;
            for(int j=0;j<22;j++){
                if(j<d){
                    assert(row[j]==row[22+j]);
                    F.push_back(dict[row[j]]|bit(y)|bit(z));
                }else{
                    F.push_back(dict[row[j]]|bit(y));
                    F.push_back(dict[row[22+j]]|bit(z));
                }
            }
            int degrees[21]{};
            assert(int(F.size())==74-d);
            for(size_t i=0;i<F.size();i++){
                int b=F[i];
                assert(PC(b)==5);
                for(size_t j=0;j<i;j++)assert(PC(b&F[j])<=2);
                for(int p=b;p;p&=p-1)degrees[__builtin_ctz(p)]++;
            }
            assert(degrees[x]==30&&degrees[y]==28&&degrees[z]==28);
            available.clear();
            int choices[20]{};
            for(int b:allowed){
                bool ok=true;
                for(size_t j=30;j<F.size();j++)if(PC(b&F[j])>=3){ok=false;break;}
                if(!ok)continue;
                available.push_back(b);
                for(int p=b;p;p&=p-1)choices[__builtin_ctz(p)]++;
            }
            int m=int(available.size());
            if(!freq[d]++||m<lo[d])lo[d]=m;
            hi[d]=max(hi[d],m);
            sums[d]+=m;
            vector<pair<int,int>> points;
            for(int p=0;p<20;p++) if(rest&bit(p))
                points.emplace_back(choices[p]+5*degrees[p],p);
            sort(points.begin(),points.end());
            bool rejected=false;
            int attempts=0;
            for(auto [score,p]:points){
                attempts++;
                S.clear();
                for(int b:available)if(b&bit(p))S.push_back(b);
                int need=28-degrees[p];
                for(int k=0;k<6;k++){
                    if(k==1||k==3||k==5)reverse(S.begin(),S.end());
                    if(k==2)sort(S.begin(),S.end(),[](int a,int b){int l=a^b;return a!=b&&(a&(l&-l));});
                    if(k==4){
                        vector<pair<int,int>> order;
                        for(int a:S){
                            int hit=0;
                            for(int b:S)hit+=PC(a&b)>2;
                            order.emplace_back(hit,a);
                        }
                        sort(order.begin(),order.end());
                        for(size_t j=0;j<S.size();j++)S[j]=order[j].second;
                    }
                    if(bound(S)<need){pass[d]=max(pass[d],k+1);rejected=true;break;}
                }
                if(rejected)break;
            }
            visits[d]=max(visits[d],attempts);
            if(!rejected){cerr<<"unresolved "<<t<<" "<<records.size()<<"\n";return 1;}
            n++;
        }
        assert(pairs.eof()&&pairs.gcount()==0);
        sort(records.begin(),records.end());
        assert(adjacent_find(records.begin(),records.end())==records.end());
        ifstream joins(src+"/join"+id+".txt"),ends(src+"/end"+id+".txt");
        for(int d=4;d<=6;d++){
            int u,v,a,b,c,h,j;
            joins>>u>>v>>a>>b>>c>>h>>j;
            assert(joins&&u==t&&v==d&&j==freq[d]);
            string line;
            do{getline(ends,line);assert(ends);}while(line.rfind("open ",0)==0);
            long long expected;
            assert(sscanf(line.c_str(),"%d%d%d%d%d%d%lld",&u,&v,&a,&b,&c,&h,&expected)==7);
            assert(u==t&&v==d&&a==1926&&b==freq[d]&&c==lo[d]&&h==hi[d]&&expected==sums[d]);
            cout<<t<<" "<<d<<" "<<freq[d]<<" "<<lo[d]<<" "<<hi[d]<<" "<<sums[d]<<" "<<visits[d]<<" "<<pass[d]<<endl;
        }
    }
    assert(n==143012);
    cout<<"Closed "<<n<<" original block families by greedy partitions alone.\n";
}
