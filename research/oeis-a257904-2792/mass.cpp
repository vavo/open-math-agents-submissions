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
void solve(int a,int d,int n){
 int M=2*n+a+d+8,x=a,low=0;
 Bits V(M),D(2*M);
 V.add(0);V.add(a);D.add(d+M);
 long long mass=d, best=0;
 int l=!!d,at=0,base=0,record=0,old=0,pos=1,neg=1;
 for(int i=1;i<=n;i++){
   while(!~V.b[low])low++;
   int k=low*64;
   for(;;k+=64){
     U w=~(V.b[k/64]|D.block(M-x+k));
     if(w){k+=__builtin_ctzll(w);break;}
   }
   if(k>M)__builtin_trap();
   V.add(k);D.add(M+k-x);mass+=abs(k-x);l++;x=k;
   long long m=l/2+1,g=m*(l+2-m)-mass;
   if(g>best){best=g;at=i;record++;base=k;}
   if(i<64||(i&(i-1)))continue;
   while(D.block(M+pos)&1)pos++;
   while(D.block(M-neg)&1)neg++;
   if(best>=min(pos,neg))__builtin_trap();
   printf("%d,%d n=%d G=%lld at=%d x=%d hits=%d near=%d\n",a,d,i,best,at,base,record,min(pos,neg));
   fflush(stdout);
 }
}
int main(){
 int seeds[][2]={{0,2},{0,0},{1,1},{3,7},{57,41},{10000,7},{10,10000},{312,144},{119,232},{17,10},{388,50},{79,428}};
 #pragma omp parallel for num_threads(6) schedule(dynamic)
 for(int i=0;i<12;i++)solve(seeds[i][0],seeds[i][1],1<<20);
}
