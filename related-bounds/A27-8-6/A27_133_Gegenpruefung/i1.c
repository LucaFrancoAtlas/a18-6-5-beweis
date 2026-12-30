// Eingang 1: N paarweise vertraegliche Auswahlen auf einem Brett (N=18 -> 30 Bloecke). Eigene Suche, keine Symmetrie-Kuerzung.
// Zelle fuer Zelle schliessen; jede Zelle hat 4 Plaetze; insgesamt duerfen 96-5N Plaetze leer bleiben.
#include "common.h"
static unsigned long long nodes=0; static long long found=0; static int stopfirst=0; static int deg[24]; static int pick[40],npick=0;
static void dfs(int c,const BS*avail,int slack);
static void choose(int c,const BS*inc,const BS*rest,int l,int t,int slack){
  if(t<l){
    int v=-1;
    while((v=bs_next(inc,v+1))>=0){
      BS ni=bs_and(inc,&adj[v]); ni=bs_and(&ni,&hi[v]);
      BS nr=bs_and(rest,&adj[v]);
      for(int k=0;k<5;k++)deg[mc[v][k]]++;
      pick[npick++]=v;
      choose(c,&ni,&nr,l,t+1,slack);
      npick--;
      for(int k=0;k<5;k++)deg[mc[v][k]]--;
      if(found&&stopfirst)return;
    }
  }
  if(l-t<=slack) dfs(c+1,rest,slack-(l-t));
}
static uint32_t closedmask=0;
static void dfs(int c_unused,const BS*avail,int slack){
  nodes++;
  if(closedmask==0xFFFFFFu){found++; if(found==1&&stopfirst){printf("  fund:");for(int i=0;i<npick;i++){printf(" [");for(int k=0;k<5;k++)printf("%d ",mc[pick[i]][k]);printf("]");}printf("\n");} return;}
  // untere Schranke fuer unvermeidbar leere Plaetze; zugleich die engste offene Zelle waehlen
  int lb=0,best=-1,bestkey=1<<30;
  for(int d=0;d<24;d++){ if(closedmask>>d&1)continue;
    BS x=bs_and(avail,&thru[d]);int have=bs_pop(&x);int l=4-deg[d];if(l>have)lb+=l-have;
    int key=have*8-l; if(key<bestkey){bestkey=key;best=d;} }
  if(lb>slack)return;
  int c=best;
  BS inc=bs_and(avail,&thru[c]); BS rest=bs_andn(avail,&thru[c]);
  closedmask|=1u<<c;
  choose(c,&inc,&rest,4-deg[c],0,slack);
  closedmask&=~(1u<<c);
}
static long long brute_cnt=0; static int brute_k;
static void brute(const BS*cand,int size){ if(size>=brute_k)brute_cnt++; int v=-1; while((v=bs_next(cand,v+1))>=0){BS nc=bs_and(cand,&adj[v]);nc=bs_and(&nc,&hi[v]);brute(&nc,size+1);} }
int main(int argc,char**argv){
  build(argv[1]); int N=atoi(argv[2]);
  BS all;memset(&all,0,sizeof all);
  if(argc>3&&!strcmp(argv[3],"sub")){ // Kontrolle: Teilmenge der Auswahlen, beide Zaehlwege
    int size=atoi(argv[4]); unsigned seed=atoi(argv[5]); srand(seed);
    int cnt=0; while(cnt<size){int i=rand()%nm; if(!bs_get(&all,i)){bs_set(&all,i);cnt++;}}
    // Schlupf so setzen, dass genau Familien mit mindestens N Auswahlen gezaehlt werden
    dfs(0,&all,96-5*N);
    brute_k=N; brute(&all,0);
    printf("kontrolle typ=%s teil=%d seed=%u N>=%d: zellensuche=%lld einfache_zaehlung=%lld %s\n",argv[1],size,seed,N,found,brute_cnt,found==brute_cnt?"GLEICH":"VERSCHIEDEN");
    return found==brute_cnt?0:1;
  }
  if(argc>3&&!strcmp(argv[3],"plant")){ // Positivkontrolle: bekannte 16er-Loesung (Brett 42) + zufaellige weitere Auswahlen
    int sol[16][5]={{0,4,14,17,23},{0,7,9,19,20},{0,5,10,15,21},{0,6,11,12,16},{6,8,13,19,21},{1,8,15,17,22},{2,7,8,12,23},{3,5,8,14,18},{5,11,13,17,20},{6,9,15,18,23},{1,10,12,18,20},{3,10,13,16,23},{1,7,14,16,21},{3,4,12,19,22},{2,4,11,18,21},{2,5,9,16,22}};
    int size=atoi(argv[4]); srand(atoi(argv[5])); int hit=0;
    for(int t=0;t<16;t++){uint32_t m=0;for(int k=0;k<5;k++)m|=1u<<sol[t][k];for(int i=0;i<nm;i++)if(mk[i]==m){bs_set(&all,i);hit++;}}
    int cnt=0; while(cnt<size){int i=rand()%nm; if(!bs_get(&all,i)){bs_set(&all,i);cnt++;}}
    dfs(0,&all,96-5*N);
    printf("positivkontrolle typ=%s eingepflanzt=%d plus=%d N>=%d: funde=%lld knoten=%llu %s\n",argv[1],hit,size,N,found,nodes,found>=1?"GEFUNDEN":"NICHT GEFUNDEN");
    return found>=1?0:1;
  }
  stopfirst=argc>3;
  for(int i=0;i<nm;i++)bs_set(&all,i);
  dfs(0,&all,96-5*N);
  printf("typ=%s N=%d knoten=%llu funde=%lld\n",argv[1],N,nodes,found);
  return 0;
}
