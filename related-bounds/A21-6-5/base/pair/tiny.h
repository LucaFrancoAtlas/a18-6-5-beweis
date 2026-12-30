struct Fast128{
 struct B{
   U lo,hi;
   inline bool empty(){return (lo|hi)==0;}
   inline int first(){if(lo)return __builtin_ctzll(lo);return __builtin_ctzll(hi)+64;}
   inline void incl(int j){auto bit=1ULL<<(j&63);if(j>=64)hi|=bit;else lo|=bit;}
   inline int pop(){return __builtin_popcountll(lo)+__builtin_popcountll(hi);}
   inline B operator&(B b){return {lo&b.lo,hi&b.hi};}
   inline B operator|(B b){return {lo|b.lo,hi|b.hi};}
   inline B operator^(B b){return {lo^b.lo,hi^b.hi};}
 };
 B adj[128],con[128],one[128],touch[19][19];int deg[128];
 bool branch(B P,int k){
   if(++nodes>=cutoff)return true;
   
   
   if(k<=1)return !P.empty();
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
    if(n>128){nodes=cutoff;return true;}
    B P{};memset(touch,0,sizeof(touch));
    for(int i=0;i<n;++i){P.incl(i);one[i]={};one[i].incl(i);}
    if(mode){
      int d[19][19]={};for(int i=0;i<n;i++)for(m p=C[i];p;p&=p-1)for(m q=p&(p-1);q;q&=q-1)d[__builtin_ctz(p)][__builtin_ctz(q)]++;
      pair<int,m>A[128];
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

