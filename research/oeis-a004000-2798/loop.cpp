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
struct R {long long all=0,active=0,drift=0,open=0,canonical=0;int duration=0;};
void show(V x){for(int i:x)printf("%d,",i);}
void run(V x,int d,int b,R& r){
 x[d]=10000-b;x[0]=10000;r.all++;
 V y=x, checkpoint=x; int gain=0;
 int j=d;
 for(int t=1;t<=512;t++){
  y=step(y);gain+=y[0]-10000;j=(2*j-1)%9+1;
  int e=y[0]-y[j];
  if(e>b||e<0){r.duration=max(r.duration,t);return;}
  if(creep(y)){r.canonical++;return;}
  if(j==d&&e==b){
   bool eq=true;for(int k=1;k<=9;k++)if(k!=d&&x[k]!=y[k])eq=false;
   if(eq){
    if(gain>0&&++r.drift<=3){
     #pragma omp critical
     {printf("growth ");show(x);printf(" step %d ",t);show(y);puts("");fflush(stdout);}
    }
    if(b<=28){
     #pragma omp critical
     {printf("cycle %d %d %d ",b,t,gain);show(x);puts("");}
    }
    return;
   }
  }
  V norm=y;norm[j]+=10000-y[0];norm[0]=10000;
  if(norm==checkpoint)return; y=norm;
  if((t&(t-1))==0)checkpoint=norm;
  if(t==1)r.active++;
 }
 ++r.open;
}
void rec(V& x,int a,int m,int d,int b,R& r){
 if(a==d){rec(x,a+1,m,d,b,r);return;}
 if(a==9||(a==8&&d==9)){x[a]=m;run(x,d,b,r);return;}
 for(int k=0;k<=m;k++){x[a]=k;rec(x,a+1,m-k,d,b,r);}
}
int main(){
 double t=omp_get_wtime();
 for(int b=0;b<=43;b++){
  R s;
  #pragma omp parallel num_threads(8)
  {
   R r;
   #pragma omp for schedule(dynamic,1)
   for(int j=0;j<9*(b+1);j++){
    V x={};int d=j%9+1,a=d==1?2:1;x[a]=j/9;rec(x,a+1,b-x[a],d,b,r);
   }
   #pragma omp critical
   {s.all+=r.all;s.active+=r.active;s.drift+=r.drift;s.open+=r.open;s.canonical+=r.canonical;s.duration=max(s.duration,r.duration);}
  }
  printf("%d %lld %lld %lld %lld %lld %d %.3f\n",b,s.all,s.active,s.drift,s.open,s.canonical,s.duration,omp_get_wtime()-t);fflush(stdout);
 }
}
