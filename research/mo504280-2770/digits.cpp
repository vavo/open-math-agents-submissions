#include <algorithm>
#include <cstdio>
#include <numeric>
#include <vector>
#include <omp.h>
using namespace std;
int main(){
for(int p:{7,11,13,17,19,23}){
 int top=0; long long amt=0;
 #pragma omp parallel for schedule(dynamic,256) num_threads(6) reduction(+:amt)
 for(int s=1;s<(1<<p);s+=2){
    int nx=__builtin_popcount(s);
    if((nx-1)*(p-nx)<p-1 || !(s&(s>>1)) || !((~s)&((~s)>>1)&((1<<(p-1))-1)))continue;
    vector<int>X,Y;for(int j=0;j<p;j++)((s>>j)&1?X:Y).push_back(j);
    int best[32]={},inv[32]={},score[32]={}; 
    for(int i=1;i<p;i++)for(int j=1;j<p;j++)if(i*j%p==1)inv[i]=j;
    for(int x:X)if(x)for(int y:Y){
       int t=x*inv[y]%p;
       if(!score[t]){
          int cnt[32]={};for(int i:X)for(int j:Y)cnt[(i+t*j)%p]++;
          score[t]=1+*min_element(cnt,cnt+p);
       }
       best[x*y%p]=max(best[x*y%p],score[t]-1);
    }
    int peak=*min_element(best+1,best+p);
    if(!peak)continue;
    amt++;
    int g=peak*1000,seen;
    // cheap upper bound
    seen=0;
    if(g+999<=seen)continue;
    // Largest strict slack for a real product covering by the digit rectangles near ratio u/v.
    int a=0,b=0,d=0;
    for(int u=1;u<=12;u++)for(int v=1;v<=12;v++)if(gcd(u,v)==1){
       int mask[600]={},lo=u*Y[0],hi=v*X.back()+u*Y.back();
       for(int i:X)for(int j:Y)mask[v*i+u*j]=1;
       int gap=0,last=lo;
       for(int i=lo+1;i<=hi;i++)if(mask[i])gap=max(gap,i-last),last=i;
       int quality=1000*(hi-lo-gap*(p-1))/(hi-lo);
       if(quality>d)d=quality,a=u,b=v;
    }
    if(!d)continue;
    #pragma omp critical
    if(g+d>top){
       top=g+d;printf("p=%d min=%d slack=%d ratio=%d/%d X=",p,peak,d,a,b);
       for(int x:X)printf("%d,",x);puts(""); fflush(stdout);
    }
 }
 printf("p=%d modular_partitions=%lld\n",p,amt);fflush(stdout);
}
}
