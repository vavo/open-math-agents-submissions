#include <algorithm>
#include <array>
#include <cstdio>
#include <numeric>
#include <random>
#include <omp.h>
using namespace std;
using V=array<int,10>; // slot zero holds total length
V step(const V& x){
 V y={}; int left=x[0],a=0,b=10,na=0,nb=0,c=0;
 while(left){
  while(!na) na=x[++a];
  while(!nb) nb=x[--b];
  int n=min(na,nb),s=a+b;
  int t=s+c; y[t%10]++;c=t/10;
  if(n>1)y[(s+c)%10]+=n-1;
  left-=n;na-=n;nb-=n;
 }
 y[1]+=c;y[0]=x[0]+c-y[0];return y;
}
bool creep(const V& x){
 return x[0]>=11 && ((x[3]==x[0]-6 && x[1]==1&&x[2]==1&&x[4]==4)||
   (x[6]==x[0]-6 && x[5]==2 && x[7]==4));
}
struct R{long long total=0,inc=0,join=0,live=0,eq=0;int maxg=-1,maxd=0;V v={};};
void show(V a){for(int i:a)printf("%d,",i);}
void test(V x,R& r){
 ++r.total; V y=step(x); if(y[0]<=x[0])return;
 ++r.inc; int peak=1;V z=x;
 for(int i=1;i<=4096;i++){
  if(creep(y)){r.join++;return;}
  if(y[0]<x[0]||y==z){
   r.eq+=y==z;
   if(peak>r.maxg){r.maxg=peak;r.v=x;}
   r.maxd=max(r.maxd,i);return;
  }
  if((i&(i-1))==0)z=y;
  y=step(y);peak=max(peak,y[0]-x[0]);
 }
 if(++r.live<=2){
  #pragma omp critical
  {printf("survivor ");show(x);printf(" at 4097 ");show(y);printf(" peak %d\n",peak);fflush(stdout);}
 }
}
void rec(V& x,int j,int n,R& r){
 if(j==9){x[9]=n;test(x,r);return;}
 for(int k=0;k<=n;k++){x[j]=k;rec(x,j+1,n-k,r);}
}
int main(){
 double t=omp_get_wtime();
 for(int n=1;n<=36;n++){
  R all;
  #pragma omp parallel num_threads(8)
  {
   R r;
   #pragma omp for schedule(dynamic,1)
   for(int k=0;k<(n+1)*(n+1);k++){
    int a=k/(n+1),b=k%(n+1);if(a+b>n)continue;
    V x={n,a,b}; rec(x,3,n-a-b,r);
   }
   #pragma omp critical
   {all.total+=r.total;all.inc+=r.inc;all.join+=r.join;all.eq+=r.eq;all.live+=r.live;
   if(r.maxg>all.maxg){all.maxg=r.maxg;all.v=r.v;}all.maxd=max(all.maxd,r.maxd);}
  }
  printf("%d %lld %lld %lld %lld %lld %d %d ",n,all.total,all.inc,all.join,all.eq,all.live,all.maxg,all.maxd);
  show(all.v);printf(" %.2f\n",omp_get_wtime()-t);fflush(stdout);
 }
}
