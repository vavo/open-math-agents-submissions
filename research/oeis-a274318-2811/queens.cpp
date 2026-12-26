#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
constexpr int N=200000, V=48, S=6*N+256;
struct Bits{
 U a[S/64+2]={};
 U get(int i){int b=i%64;return (a[i/64]>>b)|(b?a[i/64+1]<<(64-b):0);}
 void set(int i){a[i/64]|=U(1)<<(i%64);}
} rows[V],diffs[V],sums[V];
int A[V],G[V],gap[V],prevs[V],jumps[V],diag[V],exc[V],low[V],hi[V];
int main(){
 for(int x=1;x<=N;x++){
  for(int v=0;v<V;v++){
   int y=0;
   for(int i=1;!y;i+=64){
    U a=~(rows[v].get(i)|diffs[v].get(N+i-x)|sums[v].get(x+i));
    while(a){
     int b=i+__builtin_ctzll(a);
     if(find(prevs,prevs+v,b)==prevs+v){y=b;break;}
     a&=a-1;
    }
    assert(i<4*N);
   }
   rows[v].set(y);diffs[v].set(N+y-x);sums[v].set(y+x);prevs[v]=y;
   if(y==x)diag[v]=x;
   A[v]+=y>x;
   if(y-x>G[v]+1)jumps[v]++;
   G[v]=max(G[v],y-x);
   exc[v]=max(exc[v],G[v]-A[v]);
   if(v)gap[v]=max(gap[v],A[v-1]-A[v]);
   int dev=A[v]-int(0.61803398875*x);
   low[v]=min(low[v],dev);hi[v]=max(hi[v],dev);
  }
  if(x==1000||x==10000||x==50000||x==100000||x==N){
   cout<<"n "<<x<<" v diagonal A max_adjacent max_G-A jumps minDev maxDev\n";
   for(int i=0;i<V;i++)cout<<i+1<<" "<<diag[i]<<" "<<A[i]<<" "<<gap[i]<<" "<<exc[i]<<" "<<jumps[i]<<" "<<low[i]<<" "<<hi[i]<<"\n";
   cout<<flush;
  }
 }
}
