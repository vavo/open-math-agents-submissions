#include <algorithm>
#include <numeric>
#include <iostream>
#include <vector>
#include <array>
using namespace std;
using L=long long;
using H=__int128_t;
constexpr L M=186624000;
vector<L> divisors(L x){
 vector<L> v={1};
 for(L p:{2,3,5,7,11,13,17,19,23}) {
  int sz=v.size(); L a=1;
  while(x%p==0){x/=p;a*=p;for(int i=0;i<sz;i++)v.push_back(v[i]*a);}
 }
 sort(v.begin(),v.end());return v;
}
int len(H n,H k){int z=0;while(k){H r=n%k;n=k;k=r;z++;}return z;}
using Row=array<L,4>;
vector<Row> forms(L n0,L B) {
 vector<Row> ans;
 for(L p:divisors(B)){
  if(p*p>B/2)break;
  if(B%(2*p*p))continue;
  for(L u:divisors(B/(2*p*p))){
   if(u>p)break;
   if(gcd(u,p)!=1)continue;
   for(L h:divisors(B/(2*p*p*u))){
    L d=h/gcd(2*u*p,h),c=B/(2*u*p*p*h);
    if(c%d||c/d%d)continue;
    L w=B/(c/d/d);
    for(L a:{-h,h}) if((u<p||a<0)&&(u*n0+a)%gcd(M,p)==0)ans.push_back({w,u,p,a});
   }
  }
 }
 sort(ans.begin(),ans.end());return ans;
}
bool hit(L x,Row r){
 auto [w,u,p,a]=r;
 L n=x%w+3*w;
 H z=H(n)*u+a;
 if(z%p)return false;
 L k=z/p;
 return gcd(n,k)==1&&len(H(n)*n,H(k)*k)==2*len(n,k);
}
int main(){
 for(L b:{8,27,125,343,1331,2197,4913}){
  cout<<"lift "<<b<<endl;
  for(L r:{109,173,234,359,373,484,734,773,973}){
   L n0=121794+186624*r;
   auto rows=forms(n0,M*b);
   vector<int> miss;
   long cnt=0;
   for(int j=0;j<b;j++){
    auto it=find_if(rows.begin(),rows.end(),[&](Row z){return hit(n0+j*M,z);});
    if(it==rows.end())miss.push_back(j);else cnt+=it-rows.begin();
   }
   cout<<r<<" "<<miss.size()<<" "<<cnt<<" :";for(int j:miss)cout<<" "<<j;cout<<endl;
  }
 }
}
