#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <string>
#include <vector>
#include <iostream>
#include <omp.h>

using namespace std;
using U=uint64_t;
struct Big{
 static const U B=10000000000000000ULL;
 U a[18]={};int n=1;
 Big(U u=0){a[0]=u%B;if(u>=B)a[n++]=u/B;}
 void add(int i,__uint128_t u){
  while(u){
   if(i>=18)abort();
   if(i>=n)n=i+1;
   u+=a[i];a[i++]=u%B;u/=B;
  }
 }
 Big operator+(U u)const{Big r=*this;r.add(0,u);return r;}
 Big operator*(const Big& v)const{
  Big r;
  for(int i=0;i<n;i++)for(int j=0;j<v.n;j++)
   r.add(i+j,__uint128_t(a[i])*v.a[j]);
  return r;
 }
 U divide(U v){
  __uint128_t h=0;
  for(int i=n;i--;){h=h*B+a[i];a[i]=h/v;h%=v;}
  while(n>1&&!a[n-1])n--;
  return h;
 }
 string str()const{
  string r=to_string(a[n-1]);
  for(int i=n-1;i--;){auto s=to_string(a[i]);r+=string(16-s.size(),'0')+s;}
  return r;
 }
};

using D=vector<unsigned char>;
U mul(U a,U b,U m){return __uint128_t(a)*b%m;}
bool prime(U n){
 if(n<2)return false;
 for(U p:{2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97})
  if(n%p==0)return n==p;
 U d=n-1;int s=0;
 while(!(d&1))d>>=1,s++;
 for(U a:{2,325,9375,28178,450775,9780504,1795265022}){
  a%=n;if(!a)continue;
  U x=1;
  for(U e=d;e;e>>=1,a=mul(a,a,n))if(e&1)x=mul(x,a,n);
  if(x==1||x==n-1)continue;
  int i=1;
  for(;i<s;i++){x=mul(x,x,n);if(x==n-1)break;}
  if(i==s)return false;
 }
 return true;
}
struct P{U p;D d;int mx;};
vector<P> ps;
void gen(D& d,int i,int lim,vector<P>& out){
 if(2*i>=(int)d.size()){
  U p=0;
  for(int x:d)p=10*p+x;
  if(prime(p))out.push_back({p,d,*max_element(d.begin(),d.end())});
  return;
 }
 for(int j=0;j<=lim;j++){
  d[i]=d[d.size()-1-i]=j;
  gen(d,i+1,lim,out);
 }
}
struct Stats{U cnt[3][32]={},integ[3]={};int longest[3]={};};
void dfs(int pos,const D& d,int mx,const Big& t,const Big& sigma,U tau,int depth,Stats& st,bool root=false){
 for(int j=0;j<=2 && (mx<<j)<=9;j++){
  st.cnt[j][depth]++;
  st.longest[j]=max(st.longest[j],int(d.size()));
  Big sum=sigma*((2<<j)-1);
  U count=tau*(j+1);
  if(sum.divide(count)!=0)continue;
  st.integ[j]++;
  
  string m=sum.str();
  if(equal(m.begin(),m.end(),m.rbegin())){
   #pragma omp critical
   cout<<"hit "<<(t*(1<<j)).str()<<" mean "<<m<<" factors "<<depth<<endl;
  }
 }
 for(int i=0;i<pos && mx*ps[i].mx<=9;i++){
  const auto& a=ps[i];
  D c=d;
  Big v=t, geo=1;
  for(int e=1;;e++){
   D b(c.size()+a.d.size()-1);
   int high=0;
   for(int x=0;x<(int)a.d.size();x++)if(a.d[x])
    for(int y=0;y<(int)c.size();y++)if(c[y]){
     int h=b[x+y]+a.d[x]*c[y];
     if(h>9)goto next;
     b[x+y]=h;high=max(high,h);
    }
   c.swap(b);v=v*a.p;geo=geo*a.p+1;
   if(root && i==pos-1) dfs(i,c,high,v,geo*a.p+1,e+2,depth+e,st);
   else dfs(i,c,high,v,sigma*geo,tau*(e+1),depth+e,st);
  }
  next:;
 }
}
int main(){
 omp_set_num_threads(6);
 ps.push_back({11,{1,1},1});
 #pragma omp parallel for schedule(dynamic)
 for(int task=0;task<50;task++){
  int n=1+2*(task/5),f=1+2*(task%5),lim=n>15?4:9;
  if(f>lim||(f==5&&n>1))continue;
  D d(n);d[0]=d.back()=f;
  vector<P> out;gen(d,1,lim,out);
  #pragma omp critical
  ps.insert(ps.end(),out.begin(),out.end());
 }
 sort(ps.begin(),ps.end(),[](auto&a,auto&b){return pair(a.mx,a.p)<pair(b.mx,b.p);});
 for(int k=1;k<=9;k++)cout<<"max digit "<<k<<" primes "<<count_if(ps.begin(),ps.end(),[&](auto&p){return p.mx==k;})<<endl;
 Stats st[6];
 #pragma omp parallel for schedule(dynamic,64)
 for(int i=0;i<(int)ps.size();i++){
  auto& a=ps[i];
  dfs(i+1,a.d,a.mx,Big(a.p),Big(a.p)+1,2,1,st[omp_get_thread_num()],true);
 }
 for(int j=0;j<3;j++){
  cout<<"v2 "<<j;
  for(int k=1;k<32;k++){
   U cnt=0;for(auto& s:st)cnt+=s.cnt[j][k];
   if(cnt)cout<<" n"<<k<<"="<<cnt;
  }
  U integral=0;int len=0;
  for(auto& s:st)integral+=s.integ[j],len=max(len,s.longest[j]);
  cout<<" integral "<<integral<<" maxlen "<<len<<endl;
 }
}
