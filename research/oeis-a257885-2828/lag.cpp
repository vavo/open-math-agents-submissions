#include <cstdio>
#include <cstdint>
#include <algorithm>
#include <array>
using namespace std;
using U=uint64_t;
constexpr int N=8192,B=2*N+256,R=512;
struct Stat {
  array<int,6> mx[7]{};
  void add(int i,int val,int a,int d,int n,int p,int q){
    if(val>mx[i][0]) mx[i]={val,a,d,n,p,q};
  }
};
static inline void setbit(U *s,int i){ s[i>>6]|=U(1)<<(i&63); }
static inline bool getbit(U *s,int i){return (s[i>>6]>>(i&63))&1;}
void run(int a,int d,Stat &s){
  U x[B/64+3]={},y[B/32+3]={};
  setbit(x,0);setbit(x,a);setbit(y,B+d);
  int m=1,p=1,q=1,v=a,pos=0,neg=0;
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
    if(h>0){
      s.add(0,pos-p,a,d,i,p,q);
      s.add(1,h-p,a,d,i,p,q);
      s.add(2,i-2*p,a,d,i,p,q);
      s.add(3,i*1000/p,a,d,i,p,q);
      pos++;
    }else{
      s.add(4,neg-q,a,d,i,p,q);
      s.add(5,i*1000/q,a,d,i,p,q);
      neg++;
    }
    s.add(6,abs(pos-neg),a,d,i,p,q);
    setbit(y,B+h);setbit(x,u);v=u;
  }
}
int main(){
  Stat best;
  #pragma omp parallel num_threads(8)
  {
    Stat s;
    #pragma omp for schedule(dynamic)
    for(int a=0;a<=R;a++)for(int d=0;d<=R;d++)run(a,d,s);
    #pragma omp critical
    for(int j=0;j<7;j++) best.mx[j]=max(best.mx[j],s.mx[j]);
  }
  for(int i=0;i<7;i++){printf("L %d",i);for(auto x:best.mx[i])printf(" %d",x);puts("");}
}
