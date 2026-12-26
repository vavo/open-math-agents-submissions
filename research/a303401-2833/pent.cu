#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <cuda_runtime.h>
using U=unsigned;
using L=unsigned long long;
#define CHECK(expr) do { cudaError_t e=(expr); if(e!=cudaSuccess){fprintf(stderr,"%d: %s\n",__LINE__,cudaGetErrorString(e));exit(2);} }while(0)
__constant__ L shifts[512];
__device__ L countLow[4],lastLow[4];
__device__ L pent(L i){return i*(3*i-1)/2;}
__global__ void mark(U *t,L end,int offset){
    L a=blockIdx.y+offset,b=blockIdx.x*blockDim.x+threadIdx.x+a;
    L v=pent(a)+pent(b);
    if(v<end) atomicOr(t+(v>>5),1u<<(v&31));
}
__global__ void check(const U *t,L start,L end,int size){
    L n=start+32ull*(blockIdx.x*blockDim.x+threadIdx.x);
    if(n>=end)return;
    U a=0,b=0,c=0,d=0;
    for(int i=0;i<size && d!=~0u;i++){
        L s=shifts[i];
        if(s>n+31)break;
        L h=n+31-s,k=h>>5;
        U k0=(k?t[k-1]:0),k1=t[k];
        U mask=__funnelshift_r(k0,k1,(h+1)&31);
        if((h&31)==31)mask=k1;
        d|=c&mask;c|=b&mask;b|=a&mask;a|=mask;
    }
    U m=~d;
    while(m){
        int j=__ffs(m)-1;
        int w=((a>>j)&1)+((b>>j)&1)+((c>>j)&1);
        atomicAdd(countLow+w,1ull);
        atomicMax(lastLow+w,n+j);
        m&=m-1;
    }
}
int main(){
    size_t avail,total;
    CHECK(cudaMemGetInfo(&avail,&total));
    if(avail<4000000000ull)return 3;
    L N=std::min(240ull, (avail-2000000000ull)/125000000ull)*1000000000ull;
    L s[512];int sz=0;
    for(L x=1;x<N;x*=3)
      for(L y=x;x+y<N;y*=3)s[sz++]=x+y;
    std::sort(s,s+sz);
    CHECK(cudaMemcpyToSymbol(shifts,s,sz*sizeof(L)));
    U *t;
    CHECK(cudaMalloc(&t,N/8));
    CHECK(cudaMemset(t,0,N/8));
    printf("exclusive end %llu shifts %d free %zu\n",N,sz,avail);fflush(stdout);
    L A=1;
    while(A*(3*A-1)/2<N)++A;
    for(int i=0;i<A;i+=8192){
        mark<<<dim3((A+255)/256,8192),256>>>(t,N,i);
        CHECK(cudaGetLastError());
    }
    CHECK(cudaDeviceSynchronize());
    printf("marked %llu indices\n",A);fflush(stdout);
    for(L lo=1200000000;lo<N;lo+=4000000000ull){
        L hi=std::min(N,lo+4000000000ull);
        check<<<((hi-lo)+8191)/8192,256>>>(t,lo,hi,sz);
        CHECK(cudaGetLastError());
        CHECK(cudaDeviceSynchronize());
        L cnt[4],last[4];
        CHECK(cudaMemcpyFromSymbol(cnt,countLow,sizeof(cnt)));
        CHECK(cudaMemcpyFromSymbol(last,lastLow,sizeof(last)));
        printf("through %llu",hi-1);
        for(int i=0;i<4;i++)printf(" %d=%llu@%llu",i,cnt[i],last[i]);
        printf("\n");fflush(stdout);
        if(cnt[0])break;
    }
    CHECK(cudaFree(t));
}
