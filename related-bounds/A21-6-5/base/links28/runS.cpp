#include<bits/stdc++.h>
using namespace std;
using m=unsigned;
int pc(m a){return __builtin_popcount(a);}
int low(m a){return __builtin_ctz(a);}
constexpr m n=18, all=(1u<<n)-1;
m adj[n],bl[28]; int ng,idx;int G[100][18];
long long sols,steps,nodes,candidates,roots,runs,bucket=1,selected=0;
long long tab[6];
int anchor=5;m allow4=0;
m mapped[100][1<<18];
bool canonical(int left){
    // h=15. Compare the sorted block lists of the anchor under its stabilizer.
    int len=17-left;assert(len<=5&&len>=0);
    array<m,5> w={},z={};
    for(int i=0;i<len;i++)w[i]=bl[16-i];
    sort(w.begin(),w.end());
    for(int t=0;t<ng;t++){
        z={};
        for(int i=0;i<len;i++)z[i]=mapped[t][bl[16-i]];
        sort(z.begin(),z.end());
        if(z<w)return false;
    }
    return true;
}

void rec(m active,int left,m fresh,m can,m penalty,int slack);
void cover(m active,int left,m fresh,m can,m penalty,int x,m cand,int needed,bool full,int slack,m charge){
    if(needed==0){
        if(x==15){
            allow4=adj[15];candidates++;
            if(!canonical(left))return;
            ++roots;tab[17-left]++;
            if((roots%bucket)!=selected)return;
            runs++;
        }
        m u=1u<<x;
        auto drop=adj[x];
        slack-=pc(charge&drop);if(slack<0)return;
        for(m a=drop;a;a&=a-1)adj[low(a)]^=u;
        rec(active^u,left,fresh&~drop,can&~(full?drop:drop&~fresh),(penalty&~drop)|(full?(drop&fresh):0),slack);
        for(m a=drop;a;a&=a-1)adj[low(a)]^=u;
        return;
    }
    while(pc(cand)>=3*needed){
        int y=low(cand);m v=1u<<y;
        cand^=v;
        m pairs=adj[y]&cand;
        for(m b=pairs;b;b&=b-1){
            int z=low(b);m w=1u<<z;
            for(m c=(b^w)&adj[z];c;c&=c-1){
                int t=low(c);m r=1u<<t;
                m f=(1u<<x)|v|w|r;
                bl[left-1]=f;
                adj[x]^=f^(1u<<x);adj[y]^=f^v;adj[z]^=f^w;adj[t]^=f^r;
                cover(active,left-1,fresh,can,penalty,x,cand^w^r,needed-1,full,slack,charge);
                adj[x]^=f^(1u<<x);adj[y]^=f^v;adj[z]^=f^w;adj[t]^=f^r;
            }
        }
        if(!slack && (v&charge))return;
    }
}
void rec(m active,int left,m fresh,m can,m penalty,int slack){
    nodes++;
    if(left==0){
        if(penalty&active){
            for(m a=penalty&active;a;a&=a-1)if(!adj[low(a)])return;
        }
        m F=0;for(m a=active&can;a;a&=a-1)if(pc(adj[low(a)])<=1)F|=a&-a;
        for(m a=F;a;a&=a-1)if(F&adj[low(a)])return;
        sols++;
        for(m w:bl)cout<<w<<' ';
        cout<<'\n';return;
    }
    if(pc(active)<4)return;
    int x=-1,s=1000,k=0; m charge=0;
    for(m a=active;a;a&=a-1){
        int i=low(a);int d=pc(adj[i]);m u=1u<<i;
        if(!d){if(penalty&u)return;active^=u;continue;}
        if(d%3==0)charge|=u;
        int score=d*2+(d%3!=0);
        if(score<s){s=score;x=i;k=d/3-bool(penalty&u);}
    }
    if(pc(active)<4)return;
    charge&=~penalty;
    if(active==all){x=15;k=5;}
    int lowbound=max(0,k-slack);
    if(x!=15&&anchor==4)lowbound=max(lowbound,k-1-int(bool(can&(1u<<x))));
    if(x!=15&&anchor==5)lowbound=max(lowbound,k-int(bool(allow4&(1u<<x)))-int(bool(can&(1u<<x))));
    if(x==15)lowbound=anchor;
    for(int j=(x==15?anchor:min(k,left));j>=lowbound;j--){
        bool full=(can&(1u<<x))&&j==k;
        m score=charge|(full?fresh:0);
        if(pc(score&adj[x])>3*j+slack-(k-j))continue;
        cover(active,left,fresh,can,penalty,x,adj[x],j,full,slack-(k-j),score);
    }
}
int main(int argc,char**argv){
    cin.tie(nullptr);ios::sync_with_stdio(false);
    if(argc>4)anchor=stoi(argv[4]);assert(0<=anchor && anchor<=5);
    if(argc>1)bucket=stoll(argv[1]);
    if(argc>2)selected=stoll(argv[2]);
    int overlap;
    while(cin>>idx>>overlap){
        int p=1<<18,q=1<<19,u=1<<16,v=1<<17;
        bl[27]=p|q|u|v;
        for(int i=0;i<10;i++){cin>>bl[17+i];bl[17+i]|=(i<5?p:q);}
        if(overlap!=15||(argc>3&&atoi(argv[3])!=0&&idx!=atoi(argv[3])))continue;
        for(int j=0;j<18;j++){
            adj[j]=all^(1u<<j);
            for(int i=17;i<=27;i++)if(bl[i]&(1u<<j))adj[j]&=~bl[i];
        }
        int root;ifstream file("aut"+to_string(idx));file>>root>>ng;assert(file&&root==15&&ng<=100);
        for(int p=0;p<ng;p++){
            int seen=0;for(int &u:G[p]){file>>u;assert(0<=u&&u<18);seen|=1<<u;}
            assert(file&&seen==all&&G[p][15]==15);
            for(int i=0;i<18;i++)for(int j=0;j<18;j++)assert(((adj[i]>>j)&1)==((adj[G[p][i]]>>G[p][j])&1));
            for(m w=0;w<=all;w++)if(pc(w)==4){
                m z=0;for(m a=w;a;a&=a-1)z|=1u<<G[p][low(a)];mapped[p][w]=z;
            }
        }
        auto t=clock();nodes=steps=sols=runs=roots=candidates=0;fill(tab,tab+6,0);
        rec(all,17,all^(1u<<15),all^(1u<<15),0,7);
        cerr<<idx<<" candidates "<<candidates<<" prefixes "<<roots<<" pieces "<<tab[5]<<' '<<tab[4]<<' '<<tab[3]<<" runs "<<runs<<" nodes "<<nodes<<" steps "<<steps<<" ans "<<sols<<" time "<<(clock()-t)/double(CLOCKS_PER_SEC)<<endl;
    }
}
