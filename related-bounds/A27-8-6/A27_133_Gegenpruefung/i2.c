// Eingang 2: 28 Bloecke (12 feste + 16 Auswahlen), zweites volles, unbedecktes Paar p,r.
// Verfahren: Stern an p (4 Auswahlen) x Stern an r (4) x alle 8er-Cliquen im Rest. Keine Symmetrie-Kuerzung.
#include "common.h"
static long long stars_p=0,starts=0,sols=0,nodes=0; static int maxa=-1,mina=99; static long long ext_found=0;
static int sel[16];
static uint32_t blk[28];
static void check_solution(void){
  // direkte Pruefung auf 26 Punkten: 0..23 Zellen, 24=x, 25=y
  int nb=0;
  for(int i=0;i<6;i++){uint32_t m=1u<<24;for(int j=0;j<6;j++)if(cid[i][j]>=0)m|=1u<<cid[i][j];blk[nb++]=m;}
  for(int j=0;j<6;j++){uint32_t m=1u<<25;for(int i=0;i<6;i++)if(cid[i][j]>=0)m|=1u<<cid[i][j];blk[nb++]=m;}
  for(int t=0;t<16;t++)blk[nb++]=mk[sel[t]];
  for(int a=0;a<28;a++){ if(__builtin_popcount(blk[a])!=5){printf("FEHLER groesse\n");exit(3);} for(int b=a+1;b<28;b++)if(__builtin_popcount(blk[a]&blk[b])>1){printf("FEHLER linear\n");exit(3);} }
  int deg[26]={0}; uint32_t nb_of[26]={0};
  for(int a=0;a<28;a++)for(int v=0;v<26;v++)if(blk[a]>>v&1){deg[v]++;nb_of[v]|=blk[a];}
  int a_cnt=0;
  for(int u=0;u<26;u++)for(int v=u+1;v<26;v++)if(deg[u]==6&&deg[v]==6&&!(nb_of[u]>>v&1))a_cnt++;
  if(a_cnt>maxa)maxa=a_cnt; if(a_cnt<mina)mina=a_cnt;
  // Erweiterung: irgendeine 5er-Menge auf 26 Punkten, die jeden Block in hoechstens 1 Punkt trifft?
  int e[5];
  for(e[0]=0;e[0]<26;e[0]++)for(e[1]=e[0]+1;e[1]<26;e[1]++)for(e[2]=e[1]+1;e[2]<26;e[2]++)for(e[3]=e[2]+1;e[3]<26;e[3]++)for(e[4]=e[3]+1;e[4]<26;e[4]++){
    uint32_t m=(1u<<e[0])|(1u<<e[1])|(1u<<e[2])|(1u<<e[3])|(1u<<e[4]); int ok=1;
    for(int a=0;a<28&&ok;a++)if(__builtin_popcount(blk[a]&m)>1)ok=0;
    if(ok)ext_found++;
  }
  if(sols<=1){printf("  beispiel a=%d:",a_cnt);for(int a=0;a<28;a++){printf(" [");for(int v=0;v<26;v++)if(blk[a]>>v&1)printf("%d ",v);printf("]");}printf("\n");}
}
static void clique(const BS*cand,int need,int depth){
  nodes++;
  if(need==0){sols++;check_solution();return;}
  int v=-1;
  while((v=bs_next(cand,v+1))>=0){
    BS nc=bs_and(cand,&adj[v]); nc=bs_and(&nc,&hi[v]);
    if(bs_pop(&nc)>=need-1){sel[depth]=v;clique(&nc,need-1,depth+1);}
  }
}
// alle 4er-Mengen paarweise vertraeglicher Auswahlen aus cand; ruft cb
typedef void (*cbf)(void);
static void star(const BS*cand,int need,int depth,cbf cb){
  if(need==0){cb();return;}
  int v=-1;
  while((v=bs_next(cand,v+1))>=0){
    BS nc=bs_and(cand,&adj[v]); nc=bs_and(&nc,&hi[v]);
    sel[depth]=v; star(&nc,need-1,depth+1,cb);
  }
}
static int P,R;
static void after_r(void){
  starts++;
  BS c; memset(&c,0xff,sizeof c);
  for(int t=0;t<8;t++)c=bs_and(&c,&adj[sel[t]]);
  c=bs_andn(&c,&thru[P]); c=bs_andn(&c,&thru[R]);
  for(int i=nm;i<W*64;i++)c.a[i>>6]&=~(1ULL<<(i&63));
  clique(&c,8,8);
}
static void after_p(void){
  stars_p++;
  BS c=bs_andn(&thru[R],&thru[P]);
  for(int t=0;t<4;t++)c=bs_and(&c,&adj[sel[t]]);
  star(&c,4,4,after_r);
}
int main(int argc,char**argv){
  build(argv[1]);
  int pairs=0;
  for(P=0;P<24;P++)for(R=P+1;R<24;R++){
    if(crow[P]==crow[R]||ccol[P]==ccol[R])continue;
    pairs++;
    BS c=bs_andn(&thru[P],&thru[R]);
    star(&c,4,0,after_p);
  }
  printf("typ=%s auswahlen=%d paare=%d sterne_p=%lld starts=%lld knoten=%lld loesungen=%lld",argv[1],nm,pairs,stars_p,starts,nodes,sols);
  if(sols)printf(" a_min=%d a_max=%d erweiterungen=%lld",mina,maxa,ext_found);
  printf("\n");
  return 0;
}
