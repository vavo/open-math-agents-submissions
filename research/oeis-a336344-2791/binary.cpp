#include <numeric>
#include <cstdio>
#include <cstdint>
#include <vector>
using U=uint64_t;
template<class T> int len(T n,T k){int z=0;while(k){T r=n%k;n=k;k=r;z++;}return z;}
int delta(U n,U k){
 if(n<1ULL<<32)return len(n*n,k*k)-2*len(n,k);
 return len((__uint128_t)n*n,(__uint128_t)k*k)-2*len(n,k);
}
int main(){
 std::vector<U> surv{1};
 for(int s=1;s<=7;s++){
 U B=1ULL<<(3*s+4),t=1ULL<<s;
 std::vector<U> keep;
 int pm[2]={},trials=0;
 for(auto r:surv)for(U h=r;h<B;h+=s==1?2:B/8){
   U m=h+1024*B,n=m*2;int dm=delta(n,m-t),dp=delta(n,m+t);pm[0]+=dm==0;pm[1]+=dp==0;trials++;
   if(dm&&dp)keep.push_back(h);
 }
 printf("s=%d trial=%d minus=%d plus=%d miss=%zu of %llu first=%llu\n",s,trials,pm[0],pm[1],keep.size(),(unsigned long long)(B/2),(unsigned long long)(keep.empty()?0:keep.front()));fflush(stdout);
 surv.swap(keep);
 }
 for(int b=9;b<=24;b++){
 U count[5]={},first=0;
 for(U m=(1ULL<<(b-1))+1;m<1ULL<<b;m+=2){
   U n=2*m;
   bool hit=false;
   for(U t=2;t<m;t*=2)if(!delta(n,m-t)||!delta(n,m+t)){hit=true;break;}
   if(hit)continue;
   count[0]++;
   U inv=1;
   for(int i=0;i<6;i++)inv*=2-m*inv;
   for(U t=2;t<m;t*=2){
      U a=(inv+t)%(2*t),k=(a*m-1)/t;
      if(!delta(n,k)||!delta(n,n-k)){hit=true;break;}
   }
   if(hit)continue;
   count[1]++;
   for(U t=1;t<m;t*=2){
      if(!delta(n,n-1)){hit=true;break;}
      if(t>1&&(!(m%(t+1)) ? false : (std::gcd(m,t+1)==1 && (!delta(n,t+1)||!delta(n,n-t-1))))){hit=true;break;}
   }
   if(hit)continue;
   count[2]++;
   if(!first)first=n;
   if(m%3==0)count[3]++;
   if(m%15==0)count[4]++;
 }
 printf("bits %d %lu %lu %lu div3 %lu div15 %lu first %lu\n",b,count[0],count[1],count[2],count[3],count[4],first);fflush(stdout);
 }
}
