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
 vector<I> f(N+1);
 vector<int> first(N+1),mult(N+1),level(N+1);
 long long counts[50]={},failed[10]={};
 int best=0;
 for(I n=1;n<=N;n++){
   I last=f[n-1],x;
   if(sum[n])x=sum[n];
   else if(last>=n&&!at(last-n))x=last-n;
   else x=last+n;
   assert(x>0 && x<=n*(n+1)/2);
   f[n]=x;
   if(x<=N && x>n){
     if(++mult[x]==1)first[x]=n;
   }
   if(x>=M)high[x]+=n;else sum[x]+=n;
 }
 for(I j=1;j<=N;j++){
    I r=f[j],d=r-j,t=j+r+1;
    if(d<1 || t>=N || t<=r+5)continue;
    int reason=0;
    if(mult[r]!=1)reason=1;
    else if(f[r+1]!=t)reason=2;
    else if(f[r+5]!=t)reason=3;
    else if(mult[t]!=2)reason=4;
    else{
     assert(first[t]==r+1 && f[r]==j && f[t]==t+d+5);
     level[t]=level[j]+1;
     counts[level[t]]++;
     if(level[t]>best){
       best=level[t];
       printf("record %d start %lld d %lld t %lld target %lld blocked %d\n",best,j,d,t,d+4,mult[t+1]);
     }
     if(mult[t+1])reason=5;
    }
    if(d<=500)failed[reason]++;
 }
 for(int i=1;i<=best;i++)printf("level %d count %lld\n",i,counts[i]);
 for(int i=0;i<=5;i++)printf("offsets<=500 outcome %d count %lld\n",i,failed[i]);
}
