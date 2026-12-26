#include <cstdio>
#include <vector>
#include <algorithm>
#include <omp.h>
using namespace std;
using U=unsigned long long;
struct Bits {
 vector<U> b;
 Bits(int n):b(n/64+4){}
 void add(int i){b[i/64]|=1ull<<(i%64);}
 U block(int i){int t=i%64;return (b[i/64]>>t)|(t?b[i/64+1]<<(64-t):0);}
};
constexpr int N=2048,H=128,M=2*N+6;
struct Stats {int a,d,t,miss;};
Stats pos[H+1],neg[H+1];
void sample(int a,int d){
 Bits V(M),D(2*M);int x=a,low=0,dt[2*H+1]={};
 V.add(0);V.add(a);D.add(M+d);
 if(d<=H)dt[d+H]=1;
 int left=2*H-(d&&d<=H);
 for(int i=1;i<N&&left;i++){
   while(!~V.b[low])low++;
   int k=low*64;
   for(;;k+=64){
    U w=~(V.b[k/64]|D.block(M-x+k));
    if(w){k+=__builtin_ctzll(w);break;}
   }
   if(k>M)__builtin_trap();
   V.add(k);D.add(M+k-x);
   if(abs(k-x)<=H)dt[H+k-x]=i+1,--left;
   x=k;
 }
 #pragma omp critical
 for(int h=1;h<=H;h++){
   for(int s:{1,-1}){
    auto &r=s==1?pos[h]:neg[h];
    int t=dt[H+s*h];
    if(!t)r.miss++,t=N+1;
    if(t>r.t)r={a,d,t,r.miss};
   }
 }
}
int main(){
 #pragma omp parallel for num_threads(6) schedule(dynamic)
 for(int a=0;a<=512;a++)
   for(int d=0;d<=512;d++)sample(a,d);
 for(int h=1;h<=H;h++){
  auto p=pos[h],q=neg[h];printf("%d + %d at %d,%d miss %d - %d at %d,%d miss %d\n",h,p.t,p.a,p.d,p.miss,q.t,q.a,q.d,q.miss);
 }
}
