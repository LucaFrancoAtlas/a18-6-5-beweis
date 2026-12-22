/* C11. Input: target, start, stop, direction and one allroots line.
   Half-open range of second links, deterministic within a traversal. */
extern int scanf(const char *,...);
extern int printf(const char *,...);
extern void exit(int);
typedef unsigned long long U;
enum {X=131072,Y=65536,N=1024,T=N/64};
typedef struct {U a[T];} Set;
typedef struct {unsigned w[N]; Set adj[N]; int n,len;} Graph;
static Graph second,rest;
static unsigned centre,other[5000],sel[72],order[16];
static int target,start,stop,rev,type,branch,y,nother,K;
static U excluded,accepted,thirdhash,limited; static int rank3; static U weight[262144];
static U count2,inside,kept,extensions,nodes,signature;
static void check(int b){if(!b){printf("INVALID\n");exit(2);}}
static int pop(unsigned a){return __builtin_popcount(a);}
static int degree(unsigned p,int n){int d=0;for(int i=0;i<n;i++) d+=((sel[i]&p)==p);return d;}
static int deficit(unsigned p,int n){int a=0;for(unsigned q=1;q<=X;q*=2)if(q!=p){int d=degree(p|q,n);check(d<=5);a+=d<5;}return a;}
static int fits(unsigned x,int l,int h){for(int i=l;i<h;i++)if(pop(sel[i]&x)>2)return 0;return 1;}
static void put(Set *s,int i){s->a[i/64]|=1ULL<<(i%64);}
static void drop(Set *s,int i){s->a[i/64]&=~(1ULL<<(i%64));}
static int first(Set *s,int n){for(int i=0;i<n;i++)if(s->a[i])return 64*i+__builtin_ctzll(s->a[i]);return -1;}
static int size(Set *s,int n){int k=0;for(int i=0;i<n;i++)k+=__builtin_popcountll(s->a[i]);return k;}
static void add(Graph *g,unsigned v){check(g->n<N);g->w[g->n++]=v;}
static Set init(Graph *g){
 Set all={0};g->len=(g->n+63)/64;
 for(int i=0;i<g->n;i++){put(&all,i);g->adj[i]=(Set){0};
 for(int j=0;j<i;j++)if(pop(g->w[i]&g->w[j])<=2){put(&g->adj[i],j);put(&g->adj[j],i);}}
 return all;
}
static void found(void){
 for(int i=0;i<target;i++)check(pop(sel[i])==5 && fits(sel[i],0,i));
 printf("FOUND");for(int i=0;i<target;i++)printf(" %u",sel[i]);printf("\n");exit(0);
}

static U trials;
static int complete(Graph *g,Set pool,int need,int n){
 if(!need)return 1;
 int len=g->len;
 if(size(&pool,len)<need)return 0;
 nodes++;
 // Greedy independent classes. Branch from highest class down.
 int order2[N],top=0,color=0;
 Set left=pool;
 while(first(&left,len)>=0){
  ++color;
  Set q=left;int v;
  while((v=first(&q,len))>=0){
   drop(&left,v);drop(&q,v);
   if(color>=need)order2[top++]=v;
   for(int j=0;j<len;j++)q.a[j]&=~g->adj[v].a[j];
  }
 }
 while(top){
  int v=order2[--top];drop(&pool,v);
  Set next={0};
  for(int j=0;j<len;j++)next.a[j]=pool.a[j]&g->adj[v].a[j];
  sel[n]=g->w[v];
  if(complete(g,next,need-1,n+1))return 1;
 }
 return 0;
}
static void controls(void){
 unsigned seed=13;
 for(int t=0;t<120;t++){
  Graph *g=&rest;g->n=12;
  for(int i=0;i<12;i++){
   unsigned x=0;
   while(pop(x)<5){seed=1664525u*seed+1013904223u;x|=1u<<((seed>>8)%16);}
   g->w[i]=x;
  }
  Set pool=init(g);
  int best=0;
  for(unsigned m=1;m<4096;m++){
   if(pop(m)<=best)continue;
   int ok=1;
   for(int i=0;i<12;i++)if(m&(1u<<i))
    for(int j=0;j<i;j++)if((m&(1u<<j))&&pop(g->w[i]&g->w[j])>2)ok=0;
   if(ok)best=pop(m);
  }
  check(complete(g,pool,best,0)&&!complete(g,pool,best+1,0));
 }
 printf("CONTROL PASS 120"); 
}
static void process_second(void);
static void choose_group(Graph *g,Set pool,int need,int n,int mode,Set residual){
 if(!need){
  if(mode==0)process_second();
  else if(mode==1){
   extensions++;
   limited+=rank3<=10;
   excluded+=(centre==32768 && n==45);
   U h=weight[centre];
   int freq[18]={0};
   for(int i=0;i<n;i++){
     if(sel[i]&centre){
       h+=weight[sel[i]];
       for(unsigned t=sel[i]^centre;t;t&=t-1)freq[__builtin_ctz(t)]++;
     }
   }
   int full=0;for(int i=0;i<18;i++){check(freq[i]<=5);full+=freq[i]==5;}
   accepted+=full>=17-K;
   thirdhash+=h*(h^(h>>31)); trials++; if(complete(g,residual,target-n,n))found();
  }
  else found();
  return;
 }
 check(need>0 && n<target);
 int len=g->len;
 if(size(&pool,len)<need)return;
 if(mode==2)nodes++;
 /* Each independent colour contributes at most one vertex to a clique.
    Only branch on vertices outside the first need-1 colours. */
 Set left=pool;
 for(int c=1;c<need;c++){
  Set q=left;int v;
  while((v=first(&q,len))>=0){
   drop(&left,v);drop(&q,v);
   for(int j=v/64;j<len;j++)q.a[j]&=~g->adj[v].a[j];
  }
  if(first(&left,len)<0)return;
 }
 int v;
 while((v=first(&left,len))>=0){
  drop(&left,v);drop(&pool,v);
  Set next={0},remain={0};
  for(int j=0;j<len;j++){
   next.a[j]=pool.a[j]&g->adj[v].a[j];
   if(mode==1)remain.a[j]=residual.a[j]&g->adj[v].a[j];
  }
  sel[n]=g->w[v];choose_group(g,next,need-1,n+1,mode,remain);
 }
}
static void process_second(void){
 U id=count2++;
 if(id<(U)start || id>=(U)stop)return;
 inside++;
 U h=0;for(int i=20;i<35;i++){
  U v=sel[i];v=(v^(v>>30))*0xbf58476d1ce4e5b9ULL;v=(v^(v>>27))*0x94d049bb133111ebULL;h+=v^(v>>31);
 }
 signature+=(h^(h>>27))*0x94d049bb133111ebULL ^ (h<<17);
 if(target==70 && deficit(Y,35)>K)return;
 kept++;
 rest.n=0;
 for(int i=0;i<nother;i++)if(fits(other[i],20,35))add(&rest,other[i]);
 if(rest.n<target-35)return;
 Set all=init(&rest),through[16]={0};int cost[16],need[16];
 for(int i=0;i<rest.n;i++)for(unsigned v=rest.w[i];v;v&=v-1)put(&through[__builtin_ctz(v)],i);
 for(int j=0;j<16;j++){
  need[j]=20-degree(1u<<j,35);check(need[j]>0 && need[j]<=20);
  cost[j]=size(&through[j],rest.len)-need[j];order[j]=j;
  for(int i=j;i>0 && cost[order[i]]<cost[order[i-1]];i--){unsigned b=order[i-1];order[i-1]=order[i];order[i]=b;}
 }
 /* At least 5*target-18*19 saturated points, two already chosen. */
 int minimum=5*target-18*19-2;check(minimum>=1);
 for(int i=0;i<16;i++){rank3=i;
  int j=order[i];centre=1u<<j;Set r=all;
  for(int l=0;l<rest.len;l++)r.a[l]&=~through[j].a[l];
  choose_group(&rest,through[j],need[j],35,1,r);
 }
}
int main(int argc,char **argv){if(argc>1){controls();return 0;}
 for(U i=0;i<262144;i++){U v=i+0x9e3779b97f4a7c15ULL;v=(v^(v>>30))*0xbf58476d1ce4e5b9ULL;v=(v^(v>>27))*0x94d049bb133111ebULL;weight[i]=v^(v>>31);}
 check(scanf("%d%d%d%d%d%d%d",&target,&start,&stop,&rev,&type,&branch,&y)==7);
 check((target==69||target==70)&&0<=start&&start<stop);
 for(int i=0;i<5;i++)sel[i]=X|Y|(7u<<(3*i));
 for(int i=5;i<20;i++){unsigned a;check(scanf("%u",&a)==1 && a<Y);sel[i]=X|a;}
 for(int i=0;i<20;i++)check(pop(sel[i])==5 && fits(sel[i],0,i));
 K=deficit(X,20);
 for(unsigned i=0;i<Y;i++){
  unsigned v=rev?Y-1-i:i;
  if(pop(v)==4&&fits(v|Y,0,20))add(&second,v|Y);
  if(pop(v)==5&&fits(v,0,20)){check(nother<5000);other[nother++]=v;}
 }
 Set all=init(&second);
 choose_group(&second,all,15,20,0,(Set){0});
 check(trials==extensions);printf("%llu %llu %llu %llu ",excluded,accepted,thirdhash,limited);printf("DONE %d %d %d %llu %llu %llu %llu %llu %llu\n",type,branch,K,count2,inside,kept,extensions,nodes,signature);
 return 0;
}
