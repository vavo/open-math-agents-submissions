int grid12[]={72,90,130,114,117,75,20,68,88,48,84,120,112,66,63,33,14,115,62,133,116,128,100,108,105,52,27,129,93,47,118,111,85,46,32,70,138,55,95,67,11,29,41,13,4,6,81,102,40,16,8,7,1,139,137,131,17,122,143,18,12,22,106,5,127,113,109,107,3,142,49,28,98,91,71,37,103,101,97,89,53,82,38,35,44,34,94,61,2,83,79,73,121,86,15,45,42,51,123,23,43,59,19,31,134,141,69,78,36,50,39,58,125,9,74,87,25,21,104,110,96,54,64,76,26,119,10,77,57,65,56,132,140,60,135,136,24,124,92,99,30,80,126,144};
int grid13[]={120,84,96,56,138,99,55,50,104,42,80,90,140,132,105,75,81,57,38,119,161,65,76,63,78,72,108,102,116,22,159,9,146,86,49,74,124,54,48,100,164,115,166,13,169,11,31,41,141,10,68,154,30,39,85,118,19,1,167,5,7,122,145,51,88,98,26,87,47,163,157,151,149,3,79,111,16,64,18,155,142,67,139,137,131,127,113,71,134,14,32,128,27,158,37,109,107,103,101,43,121,106,15,52,45,33,8,4,61,2,97,89,59,83,95,82,117,110,77,46,129,53,17,73,29,23,93,34,92,36,112,136,148,62,123,6,94,25,125,58,12,40,165,156,70,152,20,21,91,133,143,69,35,147,66,60,144,126,160,130,24,44,153,28,114,135,162,150,168};
// Grid permutations from @Abomination81's R1 (contest final report), inserted below.
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <numeric>
#include <chrono>
#include <cuda_runtime.h>
#define OK(x) do{auto e=(x);if(e){printf("ERROR %s\n",cudaGetErrorString(e));return 2;}}while(0)
constexpr int L=169,B=256;
struct Board{int score,x[L],y[L];};
__constant__ unsigned char w[L][L];
__constant__ int W[L];
__device__ unsigned step(unsigned& z){z^=z<<13;z^=z>>17;z^=z<<5;return z;}
__global__ void run(Board *out,int n,int N,int rounds,unsigned seed){
  __shared__ int x[L],y[L],mx[L],my[L],pos[L],ban[L],best,cur;
  __shared__ int key[B],gain[B],aa[B],bb[B];
  int t=threadIdx.x,id=blockIdx.x;
  Board &save=out[id];
  unsigned z=(seed+id*B+t+1)*2654435761u; step(z);step(z);
  if(t<N){
    x[t]=save.x[t];y[t]=save.y[t];pos[x[t]*n+y[t]]=t;ban[t]=0;
    int u=0,v=0;
    for(int i=0;i<N;i++){int c=w[i][t];u+=c*save.x[i];v+=c*save.y[i];}
    mx[t]=u;my[t]=v;
  }
  if(!t)best=cur=save.score;
  __syncthreads();
  for(int it=0;it<rounds;it++){
    int a=step(z)%N,b=step(z)%N,X=x[a],Y=y[a];
    int mode=step(z)%10;
    if(mode<=6){
      if(mode>=3){if(mode&1)X=n-1-X;if(mode&2)Y=n-1-Y;if(mode==4){int j=X;X=Y;Y=j;}}
      if(mode<=3 || step(z)%2){X+=(int)(step(z)%3)-1;Y+=(int)(step(z)%3)-1;}
      if(X>=0&&X<n&&Y>=0&&Y<n)b=pos[X*n+Y];
    }
    int dx=x[b]-x[a],dy=y[b]-y[a];
    int g=(W[a]-W[b])*(dx*(x[b]+x[a])+dy*(y[b]+y[a]))
       -2*(dx*(mx[a]-mx[b])+dy*(my[a]-my[b]))+2*w[a][b]*(dx*dx+dy*dy);
    int scale=1+(id%24);
    int kick=it%2000 < 4+id%16;
    int noise=(step(z)&1023)*(kick?250:scale);
    int rank=128*g+noise;
    if(a==b || (!W[a]&&!W[b]) || ((ban[a]>it||ban[b]>it)&&cur+g<=best)) rank=-1000000000;
    key[t]=rank;gain[t]=g;aa[t]=a;bb[t]=b;
    __syncthreads();
    for(int j=B/2;j;j/=2){
      if(t<j&&key[t+j]>key[t]){key[t]=key[t+j];gain[t]=gain[t+j];aa[t]=aa[t+j];bb[t]=bb[t+j];}
      __syncthreads();
    }
    a=aa[0];b=bb[0];dx=x[b]-x[a];dy=y[b]-y[a];int val=cur+gain[0];
    bool improve=val>best;
    __syncthreads();
    if(t<N){
      int c=w[a][t]-w[b][t];
      mx[t]+=c*dx;my[t]+=c*dy;
      if(t==a||t==b){
        int sign=t==a?1:-1;x[t]+=sign*dx;y[t]+=sign*dy;
        pos[x[t]*n+y[t]]=t;ban[t]=it+3+step(z)%(5+id%25);
      }
      if(improve){save.x[t]=x[t];save.y[t]=y[t];}
    }
    if(!t){cur=val;if(improve)save.score=best=val;}
    __syncthreads();
  }
}
int main(){
  setbuf(stdout,nullptr);
  constexpr int walkers=1536,steps=6000;
  Board *d;OK(cudaMalloc(&d,walkers*sizeof(Board)));
  auto start=std::chrono::steady_clock::now();
  static Board boards[walkers];static unsigned char weight[L][L];
  for(int batch=0;batch<300;batch++){
    int n=13-batch%2,N=n*n;
    int *grid=n==13?grid13:grid12;
    int baseline=n==13?3216080:1936342,total[L]={};
    Board base{};base.score=baseline;
    for(int i=0;i<N;i++){
      base.x[grid[i]-1]=i/n;base.y[grid[i]-1]=i%n;
      for(int j=0;j<N;j++)if(i!=j)total[i]+=(weight[i][j]=std::gcd(i+1,j+1)-1);
    }
    OK(cudaMemcpyToSymbol(w,weight,sizeof(weight)));OK(cudaMemcpyToSymbol(W,total,sizeof(total)));
    std::fill_n(boards,walkers,base);
    OK(cudaMemcpy(d,boards,sizeof(boards),cudaMemcpyHostToDevice));
    run<<<walkers,B>>>(d,n,N,steps,173+batch*815731u);
    OK(cudaMemcpy(boards,d,sizeof(boards),cudaMemcpyDeviceToHost));
    double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    int best=baseline;
    for(auto &b:boards)if(b.score>best){
      best=b.score;int s=0,g[L]={};
      for(int i=0;i<N;i++){
        g[b.x[i]*n+b.y[i]]=i+1;
        for(int j=0;j<i;j++){
          int dx=b.x[i]-b.x[j],dy=b.y[i]-b.y[j];
          s+=std::gcd(i+1,j+1)*(dx*dx+dy*dy);
        }
      }
      if(s!=best||std::count(g,g+N,0)){printf("Mismatch %d %d\n",s,best);return 3;}
      printf("CANDIDATE %d %d",n,s);for(int i=0;i<N;i++)printf(" %d",g[i]);puts("");
    }
    printf("%d n%d best%d moves%lld seconds%.2f\n",batch,n,best,1LL*walkers*steps*(batch+1),seconds);
    if(best>baseline||seconds>155)break;
  }
}
