#include <bits/stdc++.h>
using namespace std;
using U=unsigned long long;
using Z=__uint128_t;
constexpr int N=1000000,M=1414215;
int spf[M+1];
vector<U> primes;
int main(){
 for(int i=2;i<=M;++i)if(!spf[i]){
  if(i%4==1)primes.push_back(i);
  for(int j=i;j<=M;j+=i)if(!spf[j])spf[j]=i;
 }
 U alive=0,admitted=0,passes=0,possible=0;
 #pragma omp parallel for num_threads(8) schedule(dynamic,200) reduction(+:alive,admitted,passes,possible)
 for(int r=2;r<=N;r++){
  U s=r&-r,v=r/s,ph=v*v,mul=1;
  while(v>1){
   U p=spf[v],t=p;
   ph=ph/p*(p-1);
   do{v/=p;t*=p*p;}while(v%p==0);
   mul*=(t-1)/(p-1);
  }
  for(U b:{1,2}){
   U m=b*r*r,u=b*s*s,S=mul*(2*u-1);
   Z A=Z(m)*ph*max<U>(1,u/2);
   assert(S%2 && S>m && A>1 && A<Z(m)*m);
   if(gcd(U(A%S),S)!=1)continue;
   alive++;
   Z R=A-1;
   for(U p:primes){
    if(p*p>=m)break;
    U d=(p+1)/2;
    if(R%d || m%p==0)continue;
    admitted++;
    Z cube=Z(p)*p*p,cut=A*(p-1)-2*cube;
    Z pow5=cube*p*p;
    if(A*(p-1)<=2*cube || cut<pow5)continue;
    Z step=U(p*p)*Z(p*p),t=pow5;
    for(int e=5;;e+=4){
     Z sig=(t*p-1)/(p-1);
     if(sig>cut)break;
     passes++;
     if(cut%sig==0){
      possible++;
      #pragma omp critical
      cout<<"check r,b,p,e "<<r<<" "<<b<<" "<<p<<" "<<e<<endl;
     }
     if(step>cut/t)break;
     t*=step;
    }
   }
  }
 }
 cout<<"survivors "<<alive<<" small-divisor "<<admitted<<" powers "<<passes<<" check "<<possible<<endl;
 assert(alive==395877);
}
