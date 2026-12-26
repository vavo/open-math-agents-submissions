#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
#include <set>
using namespace std;
using U=uint64_t;
U power(U b,U e,U p){
 U x=1;
 for(;e;e/=2,b=__uint128_t(b)*b%p)if(e%2)x=__uint128_t(x)*b%p;
 return x;
}
set<U> checked={2};
void prove(U p){
 if(checked.count(p))return;
 assert(p>2 && p%2);
 U n=p-1;
 vector<U> divs;
 for(U q=2;q*q<=n;q+=1+(q>2)){
  if(n%q)continue;
  divs.push_back(q);while(n%q==0)n/=q;
 }
 if(n>1)divs.push_back(n);
 for(U q:divs)prove(q);
 for(U a=2;a<p;a++){
  assert(power(a,p-1,p)==1);
  bool ok=true;
  for(U q:divs)if(gcd(p,power(a,(p-1)/q,p)-1)!=1)ok=false;
  if(!ok)continue;
  checked.insert(p);cout<<p<<' '<<a<<'\n';
  return;
 }
 abort();
}
int main(){
 U p;
 while(cin>>p)prove(p);
}
