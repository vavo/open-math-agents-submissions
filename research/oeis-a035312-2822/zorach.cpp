// Lookup by uint64 residue. Abort if any possible match exceeds the injective range.
#include <cstdint>
#include <cstdio>
#include <vector>
#include <algorithm>
#include <cassert>
#include <map>
using namespace std;

using U=uint64_t;
constexpr int N=22500;
constexpr unsigned mask=(1u<<29)-1;
static vector<unsigned> slot(mask+1);
static vector<U> key(mask+1);
static int a[N],small[N],live[N*8];
static U row[N];
unsigned start(U v){
 v=(v^(v>>30))*0xbf58476d1ce4e5b9ULL;
 v=(v^(v>>27))*0x94d049bb133111ebULL;
 return (v^(v>>31))&mask;
}
struct Hit{int k,i,j;};
int main(){
 int mex=1,peak=0,high=0,spread=0,prev=0,maxdiff=0,maxwait=0,when=0;
 long long checked=0,used=0,probes=0,confirmed=0,wrap=0,failures=0,paired=0;
 map<int,int> byk,bylag;
 for(int n=0;n<N;n++){
  U partial=0;int lo=0;
  for(int j=0;j<=n;j++){
   U old=row[j];int exact=small[j];
   row[j]=partial;small[j]=lo;
   partial+=old;lo=min(8*N,lo+exact);
  }
  while(mex<8*N && live[mex])mex++;
  assert(mex<8*N);
  if(prev!=mex){prev=mex;when=n;}
  maxwait=max(maxwait,n-when);
  for(int x=mex;;x++){
   assert(x<8*N);
   if(live[x])continue;
   vector<Hit> hits;
   for(int k=1;k<=n;k++){
    U v=row[k]+x;
    probes++;
    for(unsigned h=start(v);slot[h];h=(h+1)&mask)if(key[h]==v){
     int i=(slot[h]>>16)-1,j=slot[h]&65535;
     checked++;
     if(max(k,j)>43){
      wrap++;
      printf("unresolved %d %d %d %d %d\n",n,x,k,i,j);return 2;
     } // k,j<=43 implies value < (8*N)*2^43 < 2^64.
     hits.push_back({k,i,j});
     confirmed++;
    }
   }
   if(hits.empty()){a[n]=x;break;}
   for(auto [k,i,j]:hits){
    if(i==n-1 && k==j){paired++;continue;}
    byk[k]++;bylag[n-i]++;
    if(j<k || (i==n-1 && n>=4)) {
     if(failures++<12)printf("exception n=%d x=%d k=%d i=%d j=%d\n",n,x,k,i,j);
    }
    if(k>high)printf("high n=%d x=%d k=%d i=%d j=%d\n",n,x,high=k,i,j);
   }
  }
  if(n>=4 && a[n]>=a[n-1]+a[n-2])printf("upper fails %d\n",n);
  if(n>=1 && peak>=a[n]+a[n-1])printf("guard fails %d\n",n);
  if(n>=1 && peak>=mex+a[n-1])printf("first fails %d\n",n);
  maxdiff=max(maxdiff,peak-a[n]);
  spread=max(spread,a[n]-mex);
  peak=max(peak,a[n]);
  for(int j=0;j<=n;j++){
   U v=row[j]+=a[n]; small[j]=min(8*N,small[j]+a[n]);
   if(small[j]<8*N){assert(v==unsigned(small[j]) && !live[v]);live[v]=1;}
   unsigned h=start(v);
   while(slot[h])h=(h+1)&mask;
   slot[h]=((n+1)<<16)|j;key[h]=v; used++;
  }
  if(n%3000==0||n==N-1){printf("n=%d x=%d mex=%d maxwait=%d maxskip=%d drawdown=%d\n",n,a[n],mex,maxwait,spread,maxdiff);fflush(stdout);}
 }
 while(mex<8*N && live[mex])mex++;
 printf("used=%lld probes=%lld keyhits=%lld large=%lld confirmed=%lld paired=%lld exceptions=%lld mex=%d\n",used,probes,checked,wrap,confirmed,paired,failures,mex);
 for(auto [k,c]:byk)printf("k %d %d\n",k,c);
 for(auto [d,c]:bylag)if(d<=12)printf("lag %d %d\n",d,c);
 printf("starts");for(int i:a)printf(" %d",i);puts("");
}
