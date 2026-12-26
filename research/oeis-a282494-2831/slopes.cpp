#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <vector>
using namespace std;
using I=int64_t;
using U=uint64_t;
constexpr I N=I(1)<<28, W=N/64;
struct Pair {I c,y,z;};
bool square(I v){
 I t=sqrt(double(v));
 return t*t==v || (t+1)*(t+1)==v || (t-1)*(t-1)==v;
}
int main(){
 vector<Pair> ratios;
 for(I y=1;y*y<N;y++)for(I z=0;y*y+z*z<N;z++)
   if(square(y*(y+240*z)) && gcd(y,z)==1)ratios.push_back({y*y+z*z,y,z});
 sort(ratios.begin(),ratios.end(),[](Pair a,Pair b){return a.c<b.c;});
 vector<I> powers;
 for(I x=0;x*x*x*x<N;x++)powers.push_back(x*x*x*x);
 int small[10001]={};
 for(auto [c,y,z]:ratios){
   if(c>10000)break;
   for(I t=1;c*t*t<=10000;t++)for(I w=0;c*t*t+w*w<=10000;w++){
     for(I p:powers){I n=p+c*t*t+w*w;if(n>10000)break;small[n]++;}
   }
 }
 for(int n=1;n<=10000;n++)printf("T %d %d\n",n,small[n]);
 printf("N %ld slopes %zu\n",long(N),ratios.size());
 vector<U> have(W),left(W,~U(0));
 left[0]^=1;
 int a=0;
 for(int limit:{1,5,10,13,17,26,61,157,1000,10000,int(N)}){
   while(a<int(ratios.size()) && ratios[a].c<=limit){
     I c=ratios[a++].c;
     for(I t=1;c*t*t<N;t++){
       I base=c*t*t;
       for(I w=0;base+w*w<N;w++){I v=base+w*w;have[v>>6]|=U(1)<<(v&63);}
     }
   }
   I leftCount=0,primitive=0,first=N,last=0;
   int count[16]={};
   for(I i=0;i<W;i++)if(left[i]){
     for(I p:powers){
       I j=i-(p>>6); if(j<0)break;
       int b=p&63;
       U shifted=have[j]<<b;
       if(j && b)shifted|=have[j-1]>>(64-b);
       left[i]&=~shifted;
       if(!left[i])break;
     }
     for(U v=left[i];v;v&=v-1){
       I n=64*i+__builtin_ctzll(v);leftCount++;count[n%16]++;
       if(n%16){primitive++;first=min(first,n);last=n;}
     }
   }
   printf("R %d %d %ld %ld %ld %ld",limit,a,long(leftCount),long(primitive),long(first),long(last));
   for(int c:count)printf(" %d",c);
   puts("");fflush(stdout);
   if(primitive<=100 && primitive){
     for(I i=0;i<W;i++)for(U v=left[i];v;v&=v-1){
       I n=64*i+__builtin_ctzll(v);
       if(n%16)printf("M %d %ld\n",limit,long(n));
     }
   }
   if(!leftCount)break;
 }
}
