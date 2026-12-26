#include <cstdint>
#include <algorithm>
#include <iostream>
#include <vector>
#include <cassert>
using namespace std;
using U=uint64_t;
using I=uint32_t;
using W=__uint128_t;
constexpr I N=50000000;
U mul(U a,U b,U p){return W(a)*b%p;}
U power(U a,U b,U p){
 U r=1;
 while(b){if(b%2)r=mul(r,a,p);a=mul(a,a,p);b/=2;}
 return r;
}
int main(){
 vector<I> primes;
 vector<I> least(N+1);
 vector<U> sigma(N+1);
 sigma[1]=1;
 for(I n=2;n<=N;n++){
  if(!least[n])primes.push_back(least[n]=n);
  for(I p:primes){
   if(p>least[n]||p>N/n)break;
   least[n*p]=p;
  }
  I p=least[n],r=n;
  U sum=1;
  while(r%p==0){r/=p;sum=sum*p*p+U(p)+1;}
  sigma[n]=sigma[r]*sum;
 }
 auto prime=[&](U p){
  for(I q:primes){
   if(U(q)*q>p)return true;
   if(p%q==0)return false;
  }
  return true;
 };
 cout<<"range "<<N<<endl;
 I lo=3;
 while(lo<=N){
  U p=U(lo)*lo;
  I before=lo;
  while(--p>lo){
   if(!prime(p))continue;
   I stop=min<U>(min<I>(lo*2,N),p-1);
   vector<U> a(stop+1);
   a[0]=1;
   for(I k=1;k<=stop;k++)a[k]=mul(a[k-1],k,p);
   U inv=power(a[stop],p-2,p);
   for(I k=stop;k;k--){
    U t=mul(inv,a[k-1],p);
    inv=mul(inv,k,p);
    a[k]=mul(sigma[k],mul(t,t,p),p);
   }
   assert(inv==1);
   U size=1;
   while(size<2*stop)size*=2;
   vector<I> seen(size);
   I end=stop;
   for(I k=1;k<=stop;k++){
    U b=(a[k]*11400714819323198485ULL) & (size-1);
    while(seen[b]&&a[seen[b]]!=a[k])b=(b+1)&(size-1);
    if(seen[b]){end=k-1;break;}
    seen[b]=k;
   }
   if(end<lo)continue;
   cout<<lo<<" "<<end<<" "<<p<<endl;
   lo=end+1;
   break;
  }
  if(lo==before){cout<<"inspect "<<lo<<" "<<p<<endl;return 1;}
 }
}
