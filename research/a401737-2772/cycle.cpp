#include <cstdio>
#include <algorithm>
#include <vector>
#include <cstdint>
using namespace std;
constexpr int M=192, N=245760*16, W=32;
using U=uint32_t;
unsigned char a[M][N];
constexpr int P=245760;
int base;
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
  int last=N-P-1;
  while(last>=0&&row[last]==row[last+P])last--;
  base=max(base,last+1);
  if(base+i+P>N){printf("STOP uncertified i=%d base=%d\n",i,base);break;}
  int c=row[i],matches=0,height=0;
  for(int j=base;j<base+P;j++){
    matches+=row[j]==c;
    height=max(height,int(row[j]));
  }
  printf("i=%d diag=%d base=%d count=%d height=%d %s\n",i,c,base,matches,height,matches?"":"FAIL");
  fflush(stdout);
 }
}
