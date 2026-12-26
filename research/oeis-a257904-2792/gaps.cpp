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
void run(int n,int a,int d){
 int M=2*n+a+d+8,x=a,low=0;
 vector<int> dt(2*M+5),vt(M+2),seq(n+1);
 Bits V(M),D(2*M);
 V.add(0);V.add(a);D.add(d+M);dt[d+M]=1;vt[a]=1;seq[0]=a;
 for(int i=1;i<=n;i++){
   while(!~V.b[low])low++;
   int k=low*64;
   for(;;k+=64){
     U w=~(V.b[k/64]|D.block(M-x+k));
     if(w){k+=__builtin_ctzll(w);break;}
   }
   if(k>M||vt[k]||dt[M+k-x])__builtin_trap();
   V.add(k);D.add(M+k-x);dt[M+k-x]=vt[k]=i+1;seq[i]=x=k;
   if(i<512||(i&(i-1)))continue;
   int p=1,q=1;while(dt[M+p])p++;while(dt[M-q])q++;
   int maxinv=0,worst=0,rises=0,nonmin=0,drop=0,mn=M,high=0;
   for(int j=i-1;j>=0;j--){
     mn=min(mn,seq[j]);high=max(high,seq[j]);
     if(seq[j+1]>seq[j]){rises++;nonmin+=mn<seq[j];}
     if(seq[j+1]<seq[j]&&mn==seq[j+1])drop++;
   }
   for(int h=25;h<=125;h++){
     int inv=0;
     for(int j=1;j<=2*i&&j+h<M;j++)inv+=dt[M-j-h]&&dt[M-j-h]<dt[M-j];
     if(inv>maxinv)maxinv=inv,worst=h;
   }
   printf("%d,%d n=%d +%d -%d lo=%d hi=%d up=%d nonmin=%d drop=%d inv=%d@%d\n",a,d,i,p,q,low*64+__builtin_ctzll(~V.b[low]),high,rises,nonmin,drop,maxinv,worst);
   fflush(stdout);
 }
}
int main(){
 int seeds[][2]={{0,2},{0,0},{1,1},{3,7},{57,41},{10000,7},{10,10000},{312,144}};
 #pragma omp parallel for num_threads(6)
 for(int i=0;i<8;i++)run(1<<19,seeds[i][0],seeds[i][1]);
}
