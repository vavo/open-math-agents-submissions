#include <bits/stdc++.h>
using namespace std;
constexpr int T=1000000, N=T*2, K=16;
struct Bits {
 vector<uint64_t> v;
 Bits():v(N*2/64+4){}
 uint64_t slice(int i){
   int b=i/64,r=i%64;
   return (v[b]>>r)|(r?v[b+1]<<(64-r):0);
 }
 void mark(int i){v[i/64]|=1ull<<(i%64);}
 bool seen(int i){return (v[i/64]>>(i%64))&1;}
};
int main(){
 vector<array<int,K>> rows(N+1);
 for(int k=0;k<K;k++){
   Bits X,Y,C;
   vector<int> col(N*2+1,INT_MAX),diag(2*N+1,INT_MIN),opp(2*N+1,INT_MIN);
   int x0=0,cm=0,cp=0;
   for(int r=0;r<=N;r++){
     int p=INT_MIN;
     for(int x=x0;x<=2*r;){
       if(x-r>-cm && x-r<cp){x=r+cp;continue;}
       uint64_t free=~(X.slice(x)|Y.slice(2*N-2*r+x)|C.slice(N-r+x));
       if(!free){x+=64;continue;}
       x+=__builtin_ctzll(free);
       if(x>2*r)break;
       int i=0;while(i<k && rows[r][i]!=x-r)i++;
       if(i<k){++x;continue;}
       p=x-r;
       X.mark(x);Y.mark(2*N-2*r+x);C.mark(N+p);
       col[N+p]=r-p;diag[x]=p;opp[r-p]=p;
       while(x0<=2*N && X.seen(x0))x0++;
       while(cm<=N && C.seen(N-cm))cm++;
       while(cp<=N && C.seen(N+cp))cp++;
       break;
     }
     rows[r][k]=p;
   }
   // Parent labels always decrease. Remember pending path lengths in a ring
   // only if their successors are possible, keyed by both coordinates.
   map<pair<int,int>,int> waiting;
   set<int> gaps;
   long long cells=0,seeds=0,negative=0,ties=0,lower=0,dead=0,advance=0;
   int hi=0,maxlen=0,first=0,maxgap=0,which=0,maxrun=0;
   for(int y=0;y<=T;y++){
     int p=opp[y];assert(p!=INT_MIN);
     if(p<=0)continue;
     if(p>hi){for(int i=hi+1;i<p;i++)gaps.insert(i);hi=p;}else assert(gaps.erase(p));
     for(int d:gaps){
       if(d>=p)break;
       ++cells;
       int r=y+d,q=rows[r][k],h=diag[y+2*d];
       int v=col[N+d],g=p-d;assert(v>y && r<=N);
       bool left=q!=INT_MIN && q<=0;
       auto it=waiting.find({y,d});
       int dep=1;
       if(it!=waiting.end()){dep+=it->second;waiting.erase(it);}
       else {
         ++seeds;negative+=left;lower+=!left;
         assert(left || find(rows[r].begin(),rows[r].begin()+k,d)!=rows[r].begin()+k);
       }
       if(dep>maxlen){maxlen=dep;first=y;which=d;}
       maxgap=max(maxgap,p-d);
       if(h>d && q!=INT_MIN && q<d)ties++;
       if(v-y<g && col[N+d+v-y]>y){
         auto &w=waiting[{y,d+v-y}];w=max(w,dep);
       }else if(v-y>2*g && y+2*g<=T && opp[y+2*g]>d){
         auto &w=waiting[{y+2*g,d}];w=max(w,dep);
       }else dead++;
     }
     maxrun=max(maxrun,(int)waiting.size());
   }
   assert(waiting.empty());
   int i=0;
   for(int x=0;x<=T;x++){
     assert(diag[x]!=INT_MIN);
     if(diag[x]>0){i++;advance+=max(0,diag[x]-i);}
   }
   cout<<k<<" vertices "<<cells<<" sources "<<seeds<<" nonpositive "<<negative<<" lower "<<lower<<" ties "<<ties<<" maxlen "<<maxlen<<" endpoint "<<first<<","<<which<<" maxgap "<<maxgap<<" maxlive "<<maxrun<<" advance "<<advance<<endl;
 }
}
