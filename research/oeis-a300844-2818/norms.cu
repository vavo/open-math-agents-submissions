#include <cstdio>
#include <cstdlib>
#include <cuda_runtime.h>
using U = unsigned;
using L = unsigned long long;
constexpr int R=16000, N=R*R;
#define CHECK(expr) do { cudaError_t e=(expr); if(e!=cudaSuccess){fprintf(stderr,"%d: %s\n",__LINE__,cudaGetErrorString(e));exit(2);} }while(0)
__device__ U missed[2], hits[2], first[2], bins[2][17];
__device__ L hardest[2];
__global__ void build(U *table, int s,int mode){
  int a=blockIdx.z, b=blockIdx.y, c=blockIdx.x*blockDim.x+threadIdx.x;
  if(c>R)return;
  int d=a*a*(mode==1 && !s?2:1);
  if(d>R)return;
  int x=mode==0?d:b, y=mode==1?d:mode==0?b:c, z=mode==2?d:c;
  int f=x*x+y*y+z*z;
  if(f>N)return;
  L t=144ULL*x*x+(s?505ULL:441ULL)*y*y+(s?720ULL:784ULL)*z*z;
  U root=__float2uint_rn(sqrtf((float)t));
  if((L)root*root==t)atomicOr(table+(f>>5),1u<<(f&31));
}
__global__ void finish(const U *table,int s){
  int n=blockIdx.x*blockDim.x+threadIdx.x;
  if(n>N || n<s)return;
  for(int w=s;w*w<=n;w++){
    int m=n-w*w;
    if(table[m>>5] & (1u<<(m&31))){
      if(n%16==0)return;
      atomicAdd(&bins[s][w/1000],1);
      if(w>=8000)atomicMax(&hardest[s],((L)w<<32)|n);
      return;
    }
  }
  atomicAdd(&missed[s],1);atomicMin(&first[s],(U)n);
}
__global__ void countm(const U *table,int s){
  int n=blockIdx.x*blockDim.x+threadIdx.x;
  if(n<=N/32)atomicAdd(&hits[s],__popc(table[n]));
}
int main(){
  U *table,h[2],f[2]={N+1,N+1},m[2],b[2][17];
  L a[2];
  size_t sz=sizeof(U)*(N/32+1);
  CHECK(cudaMalloc(&table,sz)); CHECK(cudaMemcpyToSymbol(first,f,sizeof f));
  for(int s=0;s<2;s++){
    CHECK(cudaMemset(table,0,sz));
    for(int j=0;j<3;j++){
      build<<<dim3(R/256+1,R+1,127),256>>>(table,s,j);
      CHECK(cudaDeviceSynchronize());
      printf("system %d case %d ready\n",s+1,j);fflush(stdout);
    }
    countm<<<N/32/256+1,256>>>(table,s);
    finish<<<N/256+1,256>>>(table,s);
    CHECK(cudaDeviceSynchronize());
    CHECK(cudaMemcpyFromSymbol(h,hits,sizeof h)); CHECK(cudaMemcpyFromSymbol(f,first,sizeof f));
    CHECK(cudaMemcpyFromSymbol(m,missed,sizeof m)); CHECK(cudaMemcpyFromSymbol(a,hardest,sizeof a));
    CHECK(cudaMemcpyFromSymbol(b,bins,sizeof b));
    printf("system %d N %d norms %u missed %u first %u hard w %u at %u\n",s+1,N,h[s],m[s],f[s],(U)(a[s]>>32),(U)a[s]);
    for(U t:b[s])printf(" %u",t);
    puts("");fflush(stdout);
  }
}
