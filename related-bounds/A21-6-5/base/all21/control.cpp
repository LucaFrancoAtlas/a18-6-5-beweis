#include <bits/stdc++.h>
using namespace std;
using m=unsigned;
int pc(m a){return __builtin_popcount(a);}
int low(m a){return __builtin_ctz(a);}
void need(bool good,const char *why){if(!good)throw runtime_error(why);}
long long visits=0;
bool exactAll=false;int maxSum=0;long long localCount=0;
template<int N> struct Clique{
    using B=bitset<N>;
    B adj[N],all;
    int n;
    explicit Clique(const vector<m>& v):n(v.size()){
        need(n<=N,"graph too large");
        for(int i=0;i<n;i++){
            all.set(i);
            for(int j=0;j<i;j++)if(pc(v[i]&v[j])<=2){adj[i].set(j);adj[j].set(i);}
        }
    }
    bool has(B P,int k){
        visits++;
        if(k<=0)return true;
        if(int(P.count())<k)return false;
        if(k==1)return true;
        // Set aside k-1 independent colour classes.
        B R=P;
        for(int c=1;c<k;c++){
            if(!R.any())return false;
            B T=R;
            for(size_t v=T._Find_first();v<N;v=T._Find_first()){
                R.reset(v);T.reset(v);T&=~adj[v];
            }
        }
        // Every k-clique meets R. Branch on its first member there.
        for(size_t v=R._Find_first();v<N;v=R._Find_first()){
            R.reset(v);P.reset(v);
            if(has(P&adj[v],k-1))return true;
        }
        return false;
    }
    int bound(int cap){
        int k=min(cap,n);
        while(k>0 && !has(all,k))--k;
        return k;
    }
};
vector<m> pool[71];
m take(istream &in,int bits,int width){
    long long a;need(bool(in>>a),"missing mask");
    need(a>=0&&a<(1ll<<width)&&pc(m(a))==bits,"invalid mask");
    return m(a);
}
void finish(istream &in){string t;need(!(in>>t),"extra data");}
void readpool(const char*name){
    ifstream f(name);string line;
    for(int t=0;t<71;t++){
        need(bool(getline(f,line)),"missing template");istringstream s(line);
        for(int j=0;j<(t<5?30:29);j++){
            auto b=take(s,4,20);
            for(auto a:pool[t])need(pc(a&b)<2,"invalid template");
            pool[t].push_back(b);
        }finish(s);
    }finish(f);
}
using Blocks=vector<m>;
int pivot(const Blocks& A){
    m h=(1u<<21)-1;
    for(m b:A)h&=b;
    need(pc(h)==1,"missing unique pivot");return low(h);
}
vector<m> free_sets(const Blocks& fixed,int i,int j){
    // Forbid any triple already occupied by a fixed block.
    static unsigned epoch=0,seen[1<<20];
    ++epoch;need(epoch!=0,"too many cases");
    for(m b:fixed){
        m r=b&~((1u<<20)|(1u<<i)|(1u<<j));
        if(pc(r)==3)seen[r]=epoch;
        else if(pc(r)==4){for(m p=r;p;p&=p-1)seen[r^(p&-p)]=epoch;}
        else need(pc(r)==2,"unanchored block");
    }
    Blocks valid;
    m allowed=((1u<<20)-1)^((1u<<i)|(1u<<j));
    // Generate only ascending 5-subsets. Check every triple once.
    for(m a=allowed;a;a&=a-1)for(m b=a&(a-1);b;b&=b-1){
        m x=a&-a,y=b&-b;
        for(m c=b&(b-1);c;c&=c-1){
            m z=c&-c;if(seen[x|y|z]==epoch)continue;
            for(m d=c&(c-1);d;d&=d-1){
                m u=d&-d;
                if(seen[x|y|u]==epoch||seen[x|z|u]==epoch||seen[y|z|u]==epoch)continue;
                for(m e=d&(d-1);e;e&=e-1){
                    m v=e&-e;
                    if(seen[x|y|v]==epoch||seen[x|z|v]==epoch||seen[y|z|v]==epoch||
                        seen[x|u|v]==epoch||seen[y|u|v]==epoch||seen[z|u|v]==epoch)continue;
                    valid.push_back(x|y|z|u|v);
                }
            }
        }
    }
    return valid;
}
int control(const string& line,int row){
    istringstream s(line);string token;int t;long long a,b;
    need(bool(s>>token>>t>>a>>b)&&token=="edge"&&t>=0&&t<71,"invalid header");
    Blocks links[3];for(m r:pool[t])links[0].push_back(r|(1u<<20));
    for(int p=1;p<=2;p++)for(int k=0;k<30;k++){
        long long val;need(bool(s>>val),"truncated partner list");
        if(k==0&&val==0)continue;
        need(val>0&&val<(1ll<<21)&&pc(val)==5,"invalid block");
        links[p].push_back(m(val));
    }
    finish(s);
    int h[]={20,pivot(links[1]),pivot(links[2])};
    need(h[1]!=h[2]&&h[1]!=20&&h[2]!=20,"identical pivots");
    set<m> uniq;
    for(int i=0;i<3;i++){
        set<m> q(links[i].begin(),links[i].end());
        need(q.size()==links[i].size(),"duplicate in link");
        uniq.insert(q.begin(),q.end());
    }
    Blocks fixed(uniq.begin(),uniq.end()); int d[21]={};
    for(int r=0;r<int(fixed.size());r++){
        m F=fixed[r];for(m p=F;p;p&=p-1)d[low(p)]++;
        for(int k=0;k<r;k++)need(pc(F&fixed[k])<=2,"triple repeated");
    }
    for(int p=0;p<3;p++)need(d[h[p]]==int(links[p].size()),"mismatched pivot stars");
    Blocks V=free_sets(fixed,h[1],h[2]);
    int sum=18*30+d[20]+d[h[1]]+d[h[2]];
    vector<pair<int,int>> order;
    Blocks at[20];
    for(m msk:V)for(m p=msk;p;p&=p-1)at[low(p)].push_back(msk);
    for(int x=0;x<20;x++)if(x!=h[1]&&x!=h[2])order.emplace_back(int(at[x].size())+3*d[x],x);
    sort(order.begin(),order.end());
    int examined=0;
    for(auto[score,x]:order){
        if(!exactAll&&sum<590)break;
        int cap=30-d[x];need(cap>=0,"degree contradiction");
        int xtra=at[x].size()<=128 ? Clique<128>(at[x]).bound(cap) : Clique<512>(at[x]).bound(cap);
        sum-=cap-xtra;examined++;
    }
    maxSum=max(maxSum,sum);
    bool ok=sum<590;localCount+=ok;
    string tag="local";
    if(!ok){tag="global";Clique<512> G(V);ok=!G.has(G.all,118-int(fixed.size()));}
    cout<<row<<" "<<t<<" "<<a<<" "<<b<<" "<<h[1]<<" "<<h[2]<<" "<<fixed.size()<<" "<<V.size()<<" "<<examined<<" "<<sum<<" "<<tag<<" "<<(ok?"excluded":"open")<<'\n';
    return ok?0:1;
}
void selftest(){
    mt19937 gen(314159);
    for(int z=0;z<500;z++){
        int n=z%15;
        Blocks V;while(int(V.size())<n){
            m a=0;while(pc(a)<5)a|=1u<<(gen()%11);
            V.push_back(a);
        }
        int best=0;
        for(m p=0;p<(1u<<n);p++){
            bool good=true;
            for(m i=p;i&&good;i&=i-1)for(m j=i&(i-1);j;j&=j-1)if(pc(V[low(i)]&V[low(j)])>2){good=false;break;}
            if(good)best=max(best,pc(p));
        }
        need(Clique<128>(V).bound(n)==best&&Clique<512>(V).bound(n)==best,"clique selftest");
        Blocks fixed;

        for(int i=0;i<8;i++){m a=1u<<(18+gen()%3);while(pc(a)<5)a|=1u<<(gen()%21);fixed.push_back(a);}
        if(z<12){
            auto s=free_sets(fixed,19,18);set<m> G(s.begin(),s.end());
            for(m x=0;x<(1u<<18);x++)if(pc(x)==5){
                bool good=true;for(m b:fixed)if(pc(b&x)>2)good=false;
                need(G.count(x)==size_t(good),"free-set selftest");
            }
        }
    }
    cerr<<"PASS 500 exhaustive clique comparisons and 12 exhaustive free-set comparisons\n";
}
int main(int argc,char**argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int n=0,fails=0;
    try{
        need(argc==2 || (argc==3 && string(argv[2])=="--all"),"usage: control path/to/pool21 [--all] < edges.txt or control --test");
        exactAll=(argc==3);
        if(string(argv[1])=="--test"){selftest();return 0;}
        readpool(argv[1]);
        string l;while(getline(cin,l)){n++;fails+=control(l,n);}
        need(n>0&&cin.eof(),"empty or broken stream");
        cerr<<"rows="<<n<<" local="<<localCount<<" maxSum="<<maxSum<<" open="<<fails<<" visits="<<visits<<" cpu="<<clock()/double(CLOCKS_PER_SEC)<<endl;
        return fails?1:0;
    }catch(const exception&e){cerr<<"row "<<n<<" invalid: "<<e.what()<<endl;return 2;}
}
