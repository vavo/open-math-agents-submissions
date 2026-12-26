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
  if(p>B/(2*p))break;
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
#include <set>
#include <map>
int main(){
 for(L r:{109,173,234,359,373,484,734,773,973}){
  L n0=121794+186624*r;
  vector<int> b={8,27,125,343};
  vector<int> v{0};
  L step=1;
  for(L B:b){
   auto rows=forms(n0,M*B);
   vector<int> next;
   for(int j=0;j<B;j++){
    if(any_of(rows.begin(),rows.end(),[&](Row z){return hit(n0+j*M,z);}))continue;
    for(auto i:v){L k=i;while(k%B!=j)k+=step;next.push_back(k);}
   }
   step*=B;v.swap(next);
  }
  cout<<r<<" start "<<v.size()<<endl;
  auto rows=forms(n0,M*step);
  map<L,vector<Row>> tab;
  for(auto z:rows){
   L a=z[0]/gcd(z[0],M);
   if(none_of(b.begin(),b.end(),[&](int m){return m%a==0;}))tab[a].push_back(z);
  }
  int wins=0,nstep=2;
  for(auto &[a,rs]:tab){
   set<int> seen,bad;
   for(int j:v)seen.insert(j%a);
   for(int j:seen)if(any_of(rs.begin(),rs.end(),[&](Row z){return hit(n0+j*M,z);}))bad.insert(j);
   if(bad.empty())continue;
   v.erase(remove_if(v.begin(),v.end(),[&](int j){return bad.count(j%a);}),v.end());
   wins+=bad.size();
   if(v.size()<nstep||a>100000){cout<<"  "<<a<<" "<<v.size()<<" "<<wins<<endl;nstep=v.size()/2;}
  }
  cout<<r<<" final "<<v.size()<<" "<<wins<<" :";for(int j:v)cout<<" "<<j;cout<<endl;
 }
}
