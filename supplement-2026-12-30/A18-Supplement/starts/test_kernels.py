"""Cross-check clique enumeration and residual pruning on all graphs through order 6.
Usage: python3 test_kernels.py <path of search source>. Requires g++ and Python >=3.9.
"""
from pathlib import Path
import subprocess
import sys
import tempfile

s = Path(sys.argv[1]).read_text()
# Preserve both search routines. Swap out only the terminal witness printer,
# because the synthetic test graphs are not generated from sets of five.
start = s.index('void reduce(')
left = s.index('if(k==0){', start) + len('if(k==0){')
right = s.index('if(int(P.count())<k)', left)
end = s.index('void join(', right)
s = s[:left] + ' throw 42; }\n' + s[right:end]
alt = Path(sys.argv[1]).with_name("alternate.cpp").read_text()
s += alt[alt.index("bool can("):alt.index("void compact(")]
s += r"""
int main(){
    long long cases=0, graphs=0, answers=0;
    for(int n=1;n<=6;n++){
        const int M=1<<n;
        for(int mask=0;mask<(1<<(n*(n-1)/2));mask++){
            graphs++;
            Cliques<64> c;
            int edge=0;
            for(int i=0;i<n;i++)conflicts[i].reset();
            for(int i=0;i<n;i++)for(int j=0;j<i;j++,edge++){
                if((mask>>edge)&1){
                    conflicts[i].set(j); conflicts[j].set(i);
                }else{ c.adj[i].set(j); c.adj[j].set(i); }
            }
            bool valid[64]={};
            for(int x=0;x<M;x++){
                valid[x]=true;
                for(int i=0;i<n;i++)
                    if((x>>i&1)&&(conflicts[i]&B(x)).any())valid[x]=false;
            }
            for(int k=0;k<=n;k++){
                ++cases;
                bool emitted[64]={},exists=false;
                auto record=[&](int* path){
                    int w=0;
                    for(int i=0;i<k;i++){check(0<=path[i]&&path[i]<n);w|=1<<path[i];}
                    check(!emitted[w]);emitted[w]=true;++answers;
                };
                c.visit(bitset<64>(M-1),k,record);
                for(int x=0;x<M;x++){
                    bool expect=valid[x]&&pc(x)==k;
                    check(emitted[x]==expect);
                    if(expect)exists=true;
                }
                check(can(B(M-1),k)==exists);
                for(int i=0;i<n;i++)rows[i][0]=conflicts[i].to_ullong();
                for(int pass=0;pass<2;pass++){
                bool hit=false;
                try{if(pass)compact(B(M-1),k);else reduce(B(M-1),k);}
                catch(int code){
                    check(code==42);
                    int w=0;
                    for(int i=1;i<=k;i++){check(0<=chosen[i]&&chosen[i]<n);w|=1<<chosen[i];}
                    check(pc(w)==k&&valid[w]);hit=true;
                }
                check(hit==exists);}
            }
        }
    }
    uint64_t seed=984287;
    auto randomWord=[&](){seed=seed*6364136223846793005ull+1;return seed;};
    for(int t=0;t<4096;t++){
        B P;
        if(t<8)P=B(~U(0))<<(t*64);
        else while(P.count()<(size_t)(1+t%64))P.set((randomWord()>>32)%512);
        for(size_t j=P._Find_first();j<N;j=P._Find_next(j)){
            conflicts[j].reset();
            for(int i=0;i<8;i++){
                rows[j][i]=randomWord();
                conflicts[j]|=B(rows[j][i])<<(64*i);
            }
        }
        try{compact(P,int(P.count())+1);}catch(...){check(false);}
        int a=0;
        for(size_t j=P._Find_first();j<N;j=P._Find_next(j)){
            check(labels[a]==int(j));
            int b=0;
            for(size_t v=P._Find_first();v<N;v=P._Find_next(v)){
                check(bool((edges[a]>>b)&1)==conflicts[j][v]);b++;
            }
            a++;
        }
    }
    cout<<"OK projections=4096 graphs="<<graphs<<" cases="<<cases<<" cliques="<<answers<<"\n";
}
"""
with tempfile.TemporaryDirectory() as dest:
    src=Path(dest)/"test.cpp"
    out=Path(dest)/"test"
    src.write_text(s)
    subprocess.run(["g++", "-std=c++17", "-O2", "-march=native", str(src), "-o", str(out)],check=True)
    subprocess.run([str(out)],check=True)
