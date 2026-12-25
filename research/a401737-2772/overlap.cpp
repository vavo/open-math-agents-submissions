#include <cstdio>
#include <algorithm>
#include <vector>
#include <cstdint>
using namespace std;
constexpr int M=512, N=1<<20, W=32;
using U=uint32_t;
unsigned char a[M][N];
U mask[N];
int main(){
 for(int i=0;i<M;i++){
  auto row=a[i];
  for(int j=0;j<N;j+=W){
    U blocked[W]={};
    for(int d=W;d<=i&&d<=j;d++){
      auto b=a[i-d]+j;
      auto prev=row+j-d;
      #pragma omp simd
      for(int l=0;l<W;l++){
        U c=b[l];
        blocked[l]|= ((c==b[l-d]&&c==prev[l])?1u:0)<<c;
      }
    }
    for(int l=0;l<W;l++){
     U bits=blocked[l];
     int t=j+l;
     for(int d=1;d<=i&&d<=t;d++){ if(d==W) {d=j;continue;}
       auto b=a[i-d]+t;
       unsigned c=b[0];
       if(b[-d]==c&&row[t-d]==c)bits|=1u<<c;
     }
     row[t]=__builtin_ctz(~bits);
     if(row[t]>=31)return 3;
    }
  }
  if(i&&row[i]!=a[i-1][i-1] && i<10)printf("D(%d)=%d\n",i,row[i]);
  for(int v=0;v<i;v++)if(row[v]!=a[v][i]){printf("asymmetry %d %d\n",i,v);return 2;}
  int c=row[i],first=0;
  for(int j=i+1;j<N;j++)if(row[j]==c){
     if((j&511)==509 && j>=N/2 && !(mask[j]>>c&1))first++;
     mask[j]|=1u<<c;
  }
  if(first)printf("i=%d c=%d new(-3)=%d\n",i,c,first);
  if((i&(i+1))==0&&i>=15){
    int best=-1,pos=0;
    for(int j=N/2;j<N;j++){
     int v=__builtin_ctz(~mask[j]);
     if(v>best)best=v,pos=j;
    }
    printf("i=%d best=%d at=%d mask=%x\n",i,best,pos,mask[pos]);
    for(int b=7;b<=19;b+=2){
      U all=~0u,any=0;
      for(int j=N/2+(1<<b)-3;j<N;j+=1<<b)all&=mask[j],any|=mask[j];
      printf("  bits=%d guaranteed=%x union=%x\n",b,all,any);
    }
    fflush(stdout);
  }
 }
 for(int j=N-3;j>=N-123;j-=8){
    printf("%d %x witnesses",j,mask[j]);
    for(int c=0;c<20;c++)for(int i=0;i<M;i++)if(a[i][j]==c&&a[i][i]==c){printf(" %d:%d",c,i);break;}
    puts("");
 }
}
