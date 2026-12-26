#include <cstdio>
#include <cstdint>
#include <algorithm>
#include <array>
using namespace std;
using U=uint64_t;
constexpr int N=32768,B=2*N+256,R=192;
static inline void setbit(U *s,int i){ s[i>>6]|=U(1)<<(i&63); }
static inline bool getbit(U *s,int i){return (s[i>>6]>>(i&63))&1;}
void run(int a,int d){
  U x[B/64+3]={},y[B/32+3]={};
  setbit(x,0);setbit(x,a);setbit(y,B+d);
  int m=1,p=1,q=1,v=a,pos=0,neg=0;
  pos=d>0;
  long long e=d-pos;
  int score=-1,last=0,when=0,ep=0,best=0,sec=0;
  for(int i=1;i<=N;i++){
    while(getbit(x,m))m++;
    while(getbit(y,B+p))p++;
    while(getbit(y,B-q))q++;
    int k=m>>6,j=(B-v+64*k)>>6,z=(B-v)&63;
    U b;
    while(true){
      b=~(x[k]|(y[j]>>z)|(z?y[j+1]<<(64-z):0));
      if(b)break;
      k++;j++;
    }
    int u=64*k+__builtin_ctzll(b);
    int h=u-v;
    if(h>0){pos++;e+=h-pos;}
    else neg++;
    if(pos==neg+2){
      last=i;
      int witness=min<long long>(pos-e,d+u-a-neg-3-e);
      if(witness>score){score=witness;when=i;ep=e;}
    }
    if(i==8192)sec=score;
    if(i==16384)best=score;
    setbit(y,B+h);setbit(x,u);v=u;
  }
  if(score<500 || (a<5 && d<5))
   printf("S %d %d %d %d %d %d %d %d\n",score,a,d,last,when,ep,best,sec);
}
int main(){
  #pragma omp parallel for num_threads(8) schedule(dynamic)
  for(int a=0;a<=R;a++)for(int d=0;d<=R;d++)run(a,d);
}
