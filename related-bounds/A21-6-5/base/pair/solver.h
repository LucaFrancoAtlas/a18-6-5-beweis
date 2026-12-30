struct Filter{
 struct B{
   U lo,hi,top,tail;
   inline bool empty(){return (lo|hi|top|tail)==0;}
   inline int first(){if(lo)return __builtin_ctzll(lo);if(hi)return __builtin_ctzll(hi)+64;if(top)return __builtin_ctzll(top)+128;return __builtin_ctzll(tail)+192;}
   inline void incl(int j){auto bit=1ULL<<(j&63);switch(j>>6){case 0:lo|=bit;break;case 1:hi|=bit;break;case 2:top|=bit;break;case 3:tail|=bit;}}
   inline int pop(){return __builtin_popcountll(lo)+__builtin_popcountll(hi)+__builtin_popcountll(top)+__builtin_popcountll(tail);}
   inline B operator&(B b){return {lo&b.lo,hi&b.hi,top&b.top,tail&b.tail};}
   inline B operator|(B b){return {lo|b.lo,hi|b.hi,top|b.top,tail|b.tail};}
   inline B operator^(B b){return {lo^b.lo,hi^b.hi,top^b.top,tail^b.tail};}
 };
 B adj[256],con[256],one[256],touch[19][19];int deg[256];
 bool branch(B P,int k){
   if(++nodes>=cutoff)return true;
   if(P.pop()<k)return false;
   if(k<=1)return true;
   B R=P;
   for(int c=1;c<k;c++){
      if(R.empty())return false;
      B Q=R;
      do{
         int i=Q.first();R=R^one[i];Q=Q&con[i];
      }while(!Q.empty());
   }
   while(!R.empty()){
      int i=R.first();R=R^one[i];P=P^one[i];
      if(branch(P&adj[i],k-1))return true;
   }
   return false;
 }
 bool solve(m*C,int n,int k,int mode){
    if(n>256){nodes=cutoff;return true;}
    B P{};memset(touch,0,sizeof(touch));
    for(int i=0;i<n;++i){P.incl(i);one[i]={};one[i].incl(i);}
    if(mode){
      int d[19][19]={};for(int i=0;i<n;i++)for(m p=C[i];p;p&=p-1)for(m q=p&(p-1);q;q&=q-1)d[__builtin_ctz(p)][__builtin_ctz(q)]++;
      pair<int,m>A[256];
      for(int i=0;i<n;i++){int v=0;for(m p=C[i];p;p&=p-1)for(m q=p&(p-1);q;q&=q-1)v+=d[__builtin_ctz(p)][__builtin_ctz(q)];A[i]={mode*v,C[i]};}
      sort(A,A+n);for(int i=0;i<n;i++)C[i]=A[i].second;
    }
    for(int i=0;i<n;i++)for(m p=C[i];p;p&=p-1)for(m q=p&(p-1);q;q&=q-1)touch[__builtin_ctz(p)][__builtin_ctz(q)].incl(i);
    for(int i=0;i<n;i++){
      B a{};for(m p=C[i];p;p&=p-1)for(m q=p&(p-1);q;q&=q-1)a=a|touch[__builtin_ctz(p)][__builtin_ctz(q)];
      con[i]=a^one[i];adj[i]=a^P;
    }
    return branch(P,k);
 }
};
int mode;
