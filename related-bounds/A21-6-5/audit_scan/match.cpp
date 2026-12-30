#include <bits/stdc++.h>
#include <omp.h>
#ifdef NDEBUG
#error Assertions are required
#endif
namespace fs=std::filesystem;
using namespace std;
using u16=uint16_t;
using u32=uint32_t;
using u64=uint64_t;
struct Query { u32 t,y,z,index; array<u16,42> sets; };
using List=array<u16,18>;
struct Hit{Query q;List l;};
static_assert(sizeof(Query)==100 && sizeof(List)==36 && sizeof(Hit)==136);
struct alignas(64) Bits{
    u64 w[8];
    inline Bits operator&(const Bits& b)const{
        Bits r;for(int i=0;i<8;i++)r.w[i]=w[i]&b.w[i];return r;
    }
    inline bool empty()const{
        u64 r=0;for(int i=0;i<8;i++)r|=w[i];return !r;
    }
};
// Decode both numberings by enumerating the largest element first, in increasing order.
u16 parts[3877][4];
void decode(){
    int n=0,id[18][18][18]={};
    for(int k=2;k<18;k++)for(int j=1;j<k;j++)for(int i=0;i<j;i++){
        ++n;id[i][j][k]=n;
        for(int p=0;p<4;p++)parts[n][p]=n;
    }
    assert(n==816);
    for(int l=3;l<18;l++)for(int k=2;k<l;k++)for(int j=1;j<k;j++)for(int i=0;i<j;i++){
        ++n;parts[n][0]=id[i][j][k];parts[n][1]=id[i][j][l];
        parts[n][2]=id[i][k][l];parts[n][3]=id[j][k][l];
    }
    assert(n==3876);
}
template<class T> vector<T> readFile(const fs::path& p){
    auto n=fs::file_size(p);
    assert(n%sizeof(T)==0);
    vector<T> v(n/sizeof(T));ifstream f(p,ios::binary);
    if(n)f.read(reinterpret_cast<char*>(v.data()),n);
    assert(f && f.peek()==EOF);return v;
}
struct Job{
    string name,key;vector<fs::path> inputs;
    u64 records=0,dbsize=0,comparisons=0,count=0,passed=0;
    void run(const fs::path& root,const fs::path& dest,bool solve){
        int n=28-((stoull(key)>>43)&7)-((stoull(key)>>40)&7);
        assert(n>=16&&n<=18);
        vector<List> db=readFile<List>(root/"db"/key);
        assert(dbsize==db.size()&&!db.empty());
        for(auto& L:db){
            for(int i=0;i<n;i++)assert(L[i]&&L[i]<=3060&&(!i||L[i-1]<L[i]));
            for(int i=n;i<18;i++)assert(L[i]==0);
        }
        assert(is_sorted(db.begin(),db.end()) && adjacent_find(db.begin(),db.end())==db.end());
        vector<Hit> hits;
        alignas(64) Bits allow[3061];
        for(auto& file:inputs){
            vector<Query> queries=readFile<Query>(file);
            for(size_t offset=0;offset<queries.size();offset+=512){
                int z=min<size_t>(512,queries.size()-offset);
                Bits clear[817],valid{};
                for(int i=0;i<z;i++)valid.w[i/64]|=1ULL<<(i%64);
                fill(clear,clear+817,valid);
                for(int i=0;i<z;i++){
                    const auto& q=queries[offset+i];
                    u64 keep=~(1ULL<<(i%64));
                    for(int j=0;j<n+24;j++){
                        int x=q.sets[j];assert(x>=1&&x<=3876);
                        for(int t:parts[x])clear[t].w[i/64]&=keep;
                    }
                    for(int j=n+24;j<42;j++)assert(!q.sets[j]);
                }
                for(int l=1;l<=3060;l++){
                    auto &p=parts[l+816];
                    allow[l]=clear[p[0]]&clear[p[1]]&clear[p[2]]&clear[p[3]];
                }
                // Each selected query is returned in its original order, then by database row.
                vector<pair<int,size_t>> found;
                for(const auto& l:db){
                    Bits good=allow[l[0]]&allow[l[2]]&allow[l[4]]&allow[l[6]]
                            &allow[l[8]]&allow[l[10]]&allow[l[12]]&allow[l[14]];
                    if(good.empty())continue;
                    for(int i=1;i<16;i+=2)good=good&allow[l[i]];
                    for(int i=16;i<n;i++)good=good&allow[l[i]];
                    for(int j=0;j<8;j++)for(u64 u=good.w[j];u;u&=u-1){
                        int i=j*64+__builtin_ctzll(u);assert(i<z);
                        found.emplace_back(i,&l-db.data());
                    }
                }
                sort(found.begin(),found.end());
                int last=-1;
                for(auto [i,row]:found){
                    if(last!=i)++passed;
                    last=i;
                    hits.push_back({queries[offset+i],db[row]});
                }
            }
        }
        count=hits.size();
        if(solve){
            ofstream out(dest/name,ios::binary);
            if(!hits.empty())out.write(reinterpret_cast<const char*>(hits.data()),hits.size()*sizeof(Hit));
            out.close();assert(out);return;
        }
        vector<Hit> expected=readFile<Hit>(dest/name);
        if(hits.size()!=expected.size()||(!hits.empty()&&memcmp(hits.data(),expected.data(),hits.size()*sizeof(Hit)))){
            cerr<<"FAIL "<<name<<" independently computed "<<hits.size()<<" saved "<<expected.size()<<endl;abort();
        }
    }
};
int main(int argc,char**argv){
    if(argc<3 || !((string(argv[1])=="solve" && argc==4)||
                   (string(argv[1])=="verify" && (argc==3||argc==4)))){
        cerr<<"Usage: match solve INPUT NEW_DIRECTORY | match verify INPUT [PENDING_DIRECTORY]\n";
        return 2;
    }
    decode();
    bool solve=string(argv[1])=="solve";
    fs::path root=argv[2],dest=argc==4?fs::path(argv[3]):root/"pending";
    // Reconstruct job partitions from raw file sizes. The split affects output names only.
    map<string,Job> plan;
    set<string> keys;
    map<string,map<int,fs::path>> buckets;
    for(auto &e:fs::directory_iterator(root/"bucket")){
        string file=e.path().filename(),key=file.substr(0,file.find('-'));
        int k=stoi(file.substr(key.size()+1));
        assert(k>=5&&k<=10&&file==key+"-"+to_string(k)&&to_string(stoull(key))==key);
        assert(!buckets[key].count(k));buckets[key][k]=e.path();
        keys.insert(key);
    }
    for(auto& [key,files]:buckets){
        u64 queries=0;
        for(auto& [k,path]:files){
            assert(fs::file_size(path)%100==0);queries+=fs::file_size(path)/100;
        }
        bool split=queries*(fs::file_size(root/"db"/key)/36)>5000000000ULL;
        for(auto& [k,path]:files){
            string name=key+"-"+to_string(split?k:0);
            auto& j=plan[name];j.key=key;j.name=name;j.inputs.push_back(path);
            j.records+=fs::file_size(path)/100;
        }
    }
    if(solve){
        if(!fs::create_directories(dest)){
            cerr<<"Choose a new output directory. Existing data are never overwritten.\n";return 2;
        }
    }else{
        for(auto&e:fs::directory_iterator(dest))assert(plan.count(e.path().filename()));
    }
    for(auto&e:fs::directory_iterator(root/"db"))assert(keys.count(e.path().filename()));
    vector<Job*> tasks;
    for(auto& [name,j]:plan){
        j.dbsize=fs::file_size(root/"db"/j.key)/36;
        j.comparisons=j.records*j.dbsize; tasks.push_back(&j);
    }
    sort(tasks.begin(),tasks.end(),[](Job*a,Job*b){return a->comparisons>b->comparisons;});
    #pragma omp parallel for schedule(dynamic)
    for(int i=0;i<int(tasks.size());i++){
        auto&j=*tasks[i];
        j.run(root,dest,solve);
    }
    u64 rows=0,hits=0,passed=0,cmp=0,lists=0;
    for(auto& [name,j]:plan){
        rows+=j.records;hits+=j.count;passed+=j.passed;cmp+=j.comparisons;
        cout<<name<<" "<<j.dbsize<<" "<<j.records<<" "<<j.comparisons<<" "<<j.passed<<" "<<j.count<<"\n";
    }
    for(auto&key:keys)lists+=fs::file_size(root/"db"/key)/36;
    assert(rows==6323070&&keys.size()==168&&tasks.size()==283&&lists==15381500);
    cout<<"MATCH grids "<<keys.size()<<" jobs "<<tasks.size()<<" lists "<<lists<<" queries "<<rows
        <<" comparisons "<<cmp<<" passing "<<passed<<" hits "<<hits<<endl;
}
