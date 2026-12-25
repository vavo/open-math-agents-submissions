#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <ctime>
#include <cstdlib>
#include <cstring>
using namespace std;
using I=uint64_t;
using B=uint16_t;
constexpr int W=192, R=183;
constexpr I P=629145600, base=4110000000ULL;
struct alignas(64) Line {B b[W];};
static Line col, diag[256], copy1[W], zero;
alignas(64) static B history[W][512];
static B goal[W];
static unsigned cc[1024];
static I best[1024];
struct Group{
 int a,b;I period,stop,at=0;B *cols,*diags;
 Group(int l,int h,I p,I start):a(l),b(h),period(p),stop(start+p+W){
  size_t z=(b-a)*period;
  cols=new B[z];diags=new B[z];
  assert(P%period==0);
 }
 inline void fill(I y){
  if(at==period)at=0;
  if(y>=stop){
   size_t off=(b-a)*at;
   memcpy(col.b+a,cols+off,(b-a)*2);
   memcpy(diag[(y-b+1)&255].b+a,diags+off,(b-a)*2);
  }
 }
 void keep(I y){
  if(y<stop){
   size_t off=(b-a)*at;
   if(y>=stop-W)assert(!memcmp(col.b+a,cols+off,(b-a)*2));
   memcpy(cols+off,col.b+a,(b-a)*2);
   memcpy(diags+off,diag[(y-b+1)&255].b+a,(b-a)*2);
   if(y+1==stop)printf("period verified rows %d..%d at %llu\n",a,b-1,(unsigned long long)y);
  }
  ++at;
 }
};
static inline unsigned eval(const B* __restrict c,const B* __restrict d,const B* __restrict h){
 unsigned short u=0;
 #pragma omp simd reduction(|:u)
 for(int i=0;i<W;i++)u|=c[i]&d[i]&h[i];
 return ((u+1)&~u)&1023;
}
int main(){
 setbuf(stdout,nullptr);
 Group g[]={{0,128,245760,2000000},{128,160,19660800,180000000},
 {160,172,78643200,730000000},{172,174,314572800,795000000}};
 int j0=0;
 for(I y=0;y<base+P+W;++y){
  memset(diag[y&255].b,0,sizeof(Line));
  for(auto& k:g)k.fill(y);
  while(j0<4&&y>=g[j0].stop)j0++;
  int start=j0==4?174:g[j0].a;
  for(int x=start;x<R;x++){
   Line &d=diag[(y-x)&255];
   B *h=history[x];
   unsigned v=eval(col.b,d.b,h+((y-x)&255));
   h[y&255]=h[(y&255)+256]=v;
   col.b[x]=v;
   d.b[x]=v;
   if(y==I(x))goal[x]=v;
  }
  for(auto& k:g)k.keep(y);
  if(y==182){for(int i=0;i<R;i++)printf("%d",__builtin_ctz(goal[i]));puts("");}
  if(y<base+192&&y>=base)copy1[y-base]=col;
  if(y>=base+P)assert(!memcmp(copy1[y-base-P].b,col.b,R*2));
  if(y>=base&&y<base+P){
   unsigned m=0;
   #pragma omp simd reduction(|:m)
   for(int x=0;x<R;x++)m|=(col.b[x]&goal[x]);
   if(cc[m]++==0){
    best[m]=y;
    if(m>=511&&(m&511)==511){
     printf("match %u %llu",m,(unsigned long long)y);
     for(int x=0;x<R;x++)if(col.b[x]&goal[x])printf(" %d:%d",x,__builtin_ctz(goal[x]));
     puts("");
    }
   }
  }
  if(y%50000000==0||y==3000000)printf("%llu %.2f sec\n",(unsigned long long)y,clock()/double(CLOCKS_PER_SEC));
 }
 for(int i=0;i<1024;i++)if(cc[i]&&((i&255)==255||i>=512))printf("class %d %u %llu\n",i,cc[i],(unsigned long long)best[i]);
 puts("verified");
}
