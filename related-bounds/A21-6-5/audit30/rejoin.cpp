#include <bits/stdc++.h>
using namespace std;
using Row=array<uint16_t,22>;
using Match=array<Row,2>;
using Key=array<uint16_t,6>;
int pop(int x){return __builtin_popcount(x);}
int idx[1<<18],sub[3877],snap[37][3877];
int level(const Row &r){int d=0;while(d<6&&r[d]<=816)d++;return d;}
Key key(const Row &r){
    Key k{};
    for(int i=0;i<6&&r[i]<=816;i++)k[5-i]=r[i];
    return k;
}
Row applyRow(const Row&r,int h){
    Row a;
    for(int i=0;i<22;i++)a[i]=snap[h][r[i]];
    sort(a.begin(),a.end());
    return a;
}
Key action(Key k,int h){
    for(auto &b:k)b=snap[h][b];
    sort(k.begin(),k.end());reverse(upper_bound(k.begin(),k.end(),0),k.end());
    return k;
}
// The file order within a batch need not match our grouping order.
vector<Row> readRows(const string &dir,int side) {
    vector<Row> r;
    r.reserve(6800000);
    for(int j=0;j<10;j++){
        string path=dir+"-"+to_string(side)+"-"+to_string(j*9200);
        ifstream f(path,ios::binary|ios::ate);assert(f);
        int n=f.tellg();assert(n>0&&n%44==0);
        size_t start=r.size();
        r.resize(start+n/44);
        f.seekg(0);f.read((char*)&r[start],n);assert(f);
    }
    for(auto &a:r){
        for(int i=0;i<22;i++)assert(a[i]>0&&a[i]<=3876&&(i==0||a[i-1]<a[i]));
        assert(a[3]<=816&&a[6]>816);
    }
    sort(r.begin(),r.end());r.erase(unique(r.begin(),r.end()),r.end());
    return r;
}
// All retained rows must be fixed under the canonical key criterion.
// The fibre of each key must be closed under its stabilizer.
void closure(vector<Row>const&r,int g) {
    for(size_t i=0,j=0;i<r.size();i=j){
        Key k=key(r[i]);
        for(;j<r.size()&&key(r[j])==k;j++);
        for(int h=0;h<g;h++){
            Key z=action(k,h);assert(z>=k);
            if(z==k&&h!=0)for(size_t a=i;a<j;a++){
                Row q=applyRow(r[a],h);
                assert(binary_search(r.begin()+i,r.begin()+j,q));
            }
        }
    }
}
int main(int argc,char**argv){
    assert(argc==2&&sizeof(Row)==44);
    const string src=argv[1];
    static_assert(sizeof(Match)==88);
    int next=1;
    for(int k:{3,4})for(int v=1;v<(1<<18);v++)if(pop(v)==k){idx[v]=next;sub[next++]=v;}
    assert(next==3877);
    int total=0;
    for(int t=0;t<5;t++){
        const string id=to_string(t),dir=src+"/batch/"+id;
        int a,b,c,g,s;
        ifstream f(src+"/case"+id);f>>a>>b>>c>>g>>s;
        assert(f&&a==t&&g<=36);
        for(int h=0;h<g+s;h++){
            int p[18];
            for(int &q:p){f>>q;assert(f&&0<=q&&q<18);}
            for(int i=1;i<3877;i++){
                int m=0;
                for(int j=0;j<18;j++)if(sub[i]>>j&1)m|=1<<p[j];
                snap[h][i]=idx[m];
                assert(snap[h][i]>0&&(h>0||snap[h][i]==i));
            }
        }
        auto A=readRows(dir,0);
        closure(A,g);
        vector<Row>B;
        if(s){
            // Deliberately use the last transporter to break a tie.
            B.reserve(A.size());
            for(size_t i=0,j=0;i<A.size();i=j){
                Key k=key(A[i]),w=action(k,g),best=action(w,0);
                int opt=0;
                for(int h=1;h<g;h++){auto q=action(w,h);if(q<=best)best=q,opt=h;}
                for(;j<A.size()&&key(A[j])==k;j++){
                    Row z;
                    for(int v=0;v<22;v++)z[v]=snap[opt][snap[g][A[j][v]]];
                    sort(z.begin(),z.end());
                    assert(key(z)==best);
                    B.push_back(z);
                }
            }
            sort(B.begin(),B.end());assert(adjacent_find(B.begin(),B.end())==B.end());
        }else B=readRows(dir,1);
        closure(B,g);
        vector<Match> result;
        long long la[7]{},lb[7]{},num[7]{},equal[7]{},compatible[7]{};
        for(auto&r:A)la[level(r)]++;
        for(auto&r:B)lb[level(r)]++;
        // In forward row order a shorter key follows its strict extensions.
        auto forward=[](Row const&r){
             Key k;for(int u=0;u<6;u++)k[u]=min<int>(r[u],817);return k;};
        size_t j=0;
        for(size_t i=0,u=0;i<A.size();i=u){
            auto k=forward(A[i]);
            for(;u<A.size()&&forward(A[u])==k;u++);
            while(j<B.size()&&forward(B[j])<k)j++;
            size_t v=j;
            for(;v<B.size()&&forward(B[v])==k;v++);
            if(v==j)continue;
            int d=level(A[i]);num[d]++;
            equal[d]+=(v-j)*(u-i);
            for(size_t p=i;p<u;p++)for(size_t q=j;q<v;q++){
                bool ok=true;
                for(int a=d;a<22&&ok;a++)for(int b=d;b<22;b++)
                    if(pop(sub[A[p][a]]&sub[B[q][b]])>2){ok=false;break;}
                if(ok){compatible[d]++;result.push_back({A[p],B[q]});}
            }
            j=v;
        }
        ifstream file(src+"/pairs"+id,ios::binary|ios::ate);assert(file&&long(file.tellg())==long(result.size()*88));
        vector<Match> stored(result.size());file.seekg(0);file.read((char*)stored.data(),stored.size()*88);assert(file);
        sort(stored.begin(),stored.end());
        assert(stored==result);
        ifstream totals(src+"/join"+id+".txt");
        for(int d=4;d<=6;d++){
            for(long long v:vector<long long>{t,d,la[d],lb[d],num[d],equal[d],compatible[d]}){
                long long w;totals>>w;assert(totals&&w==v);cout<<v<<" ";
            }
            cout<<endl;
        }
        total+=result.size();
    }
    assert(total==143012);
    cout<<"All canonical fibres closed under stabilizers. All joins agree.\n";
}
