#include <cstdio>
#include <cassert>
#include <vector>
#include <unordered_map>
#include <algorithm>
using namespace std;
using I=long long;
int main(){
 constexpr I N=1LL<<26,M=N*8;
 vector<I> sum(M);
 unordered_map<I,I> high;
 sum[0]=-1;
 auto at=[&](I x)->I {
   if(x<M)return sum[x];
   auto it=high.find(x);return it==high.end()?0:it->second;
 };
 I last=0,pen=0,hole=1,peak=0,rebound=0,tries=0,extra=0;
 char prev='0';
 I ct[256]={},late[256]={};
 for(I n=1;n<=N;n++){
   I x;char op;
   if(last==n+hole)tries++;
   if(sum[n]){x=sum[n];op='I';}
   else if(last>=n&&!at(last-n)){x=last-n;op='S';}
   else{x=last+n;op='P';}
   assert(x>0&&x<=n*(n+1)/2);
   if(n<=15)printf("term %lld %lld %c\n",n,x,op);
   if(x==hole)printf("hit %lld at %lld by %c%c pen %lld last %lld tries %lld\n",hole,n,prev,op,pen,last,tries);
   if(x<=100000&&n>x*100&&!at(x)){late[int(prev)]++;if(op=='I')extra++;}
   if(x>=M)high[x]+=n;
   else sum[x]+=n;
   if(x==hole){while(at(hole))hole++;tries=0;}
   peak=max(peak,x);
   if(n==2*last+1)rebound++;
   ct[int(op)]++;prev=op;pen=last;last=x;
   if((n&(n-1))==0&&n>=16384){
     I holes=0;for(I k=1;k<=min(n,100000LL);k++)holes+=!at(k);
     printf("N %lld mex %lld missing %lld peak %lld I %lld S %lld P %lld before-late I %lld S %lld P %lld sum-late %lld\n",n,hole,holes,peak,ct['I'],ct['S'],ct['P'],late['I'],late['S'],late['P'],extra);
     fflush(stdout);
   }
 }
}
