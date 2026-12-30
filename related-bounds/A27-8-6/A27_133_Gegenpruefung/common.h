// Eigene, unabhaengige Nachrechnung (Claude, 24.12.2026). Kein Code aus dem Paket.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define W 11
#define MAXM 800
typedef struct { uint64_t a[W]; } BS;
static int nm; static uint32_t mk[MAXM]; static int mc[MAXM][5];
static BS adj[MAXM], thru[24], hi[MAXM];
static int cid[6][6], crow[24], ccol[24];
static inline int bs_pop(const BS*x){int s=0;for(int i=0;i<W;i++)s+=__builtin_popcountll(x->a[i]);return s;}
static inline void bs_set(BS*x,int i){x->a[i>>6]|=1ULL<<(i&63);}
static inline int bs_get(const BS*x,int i){return (x->a[i>>6]>>(i&63))&1;}
static inline BS bs_and(const BS*x,const BS*y){BS r;for(int i=0;i<W;i++)r.a[i]=x->a[i]&y->a[i];return r;}
static inline BS bs_andn(const BS*x,const BS*y){BS r;for(int i=0;i<W;i++)r.a[i]=x->a[i]&~y->a[i];return r;}
static inline int bs_next(const BS*x,int from){ // kleinster Index >= from, sonst -1
  for(int w=from>>6;w<W;w++){uint64_t v=x->a[w]; if(w==(from>>6)) v&=~0ULL<<(from&63); if(v) return w*64+__builtin_ctzll(v);} return -1;}
static void build(const char*type){
  int sig[6];
  if(!strcmp(type,"6")){for(int i=0;i<6;i++)sig[i]=(i+1)%6;}
  else if(!strcmp(type,"42")){int s[6]={1,2,3,0,5,4};memcpy(sig,s,sizeof s);}
  else if(!strcmp(type,"33")){int s[6]={1,2,0,4,5,3};memcpy(sig,s,sizeof s);}
  else if(!strcmp(type,"222")){int s[6]={1,0,3,2,5,4};memcpy(sig,s,sizeof s);}
  else {fprintf(stderr,"typ?\n");exit(2);}
  int n=0;
  for(int i=0;i<6;i++)for(int j=0;j<6;j++){ if(j==i||j==sig[i]){cid[i][j]=-1;} else {cid[i][j]=n;crow[n]=i;ccol[n]=j;n++;} }
  if(n!=24){fprintf(stderr,"zellen %d\n",n);exit(2);}
  // alle 5er-Auswahlen: je Zeile hoechstens eine Zelle, je Spalte hoechstens eine
  nm=0;
  for(int skip=0;skip<6;skip++){
    int rows[5],k=0;for(int i=0;i<6;i++)if(i!=skip)rows[k++]=i;
    int c[5];
    for(c[0]=0;c[0]<6;c[0]++)for(c[1]=0;c[1]<6;c[1]++)for(c[2]=0;c[2]<6;c[2]++)for(c[3]=0;c[3]<6;c[3]++)for(c[4]=0;c[4]<6;c[4]++){
      int used=0,ok=1;uint32_t m=0;
      for(int t=0;t<5&&ok;t++){ if(used>>c[t]&1)ok=0; used|=1<<c[t]; int id=cid[rows[t]][c[t]]; if(id<0)ok=0; else m|=1u<<id; }
      if(!ok)continue;
      mk[nm]=m; for(int t=0;t<5;t++)mc[nm][t]=cid[rows[t]][c[t]]; nm++;
    }
  }
  memset(adj,0,sizeof adj);memset(thru,0,sizeof thru);memset(hi,0,sizeof hi);
  for(int a=0;a<nm;a++){
    for(int b=0;b<nm;b++){ if(a!=b&&__builtin_popcount(mk[a]&mk[b])<=1)bs_set(&adj[a],b); if(b>a)bs_set(&hi[a],b);}
    for(int t=0;t<5;t++)bs_set(&thru[mc[a][t]],a);
  }
}
