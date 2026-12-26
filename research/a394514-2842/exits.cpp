#include <bits/stdc++.h>
using namespace std;
constexpr int N=12000000,M=40000000,K=4096;
vector<int> spf(M+1),a(N+1),pos(M+1),u(K+1,1);
vector<vector<int>> pred(K+1);
int below(int p,int j){
 if(p>K){while(j&&pos[p*j])--j;return p*j;}
 auto &b=pred[p];
 int k=j;
 while(k&&pos[p*k])k=b[k];
 while(j!=k){int l=b[j];b[j]=k;j=l;}
 return k*p;
}
int above(int p){
 int j=p<=K?u[p]:1;
 while(j<=M/p&&pos[p*j])++j;
 if(p<=K)u[p]=j;
 return j<=M/p?j*p:M+1;
}
int main(){
 for(int i=2;i<=M;++i)if(!spf[i]){
  for(int j=i;j<=M;j+=i)if(!spf[j])spf[j]=i;
  if(i<=K){pred[i].resize(M/i+1);iota(pred[i].begin(),pred[i].end(),-1);}
 }
 a[1]=pos[1]=1;a[2]=pos[2]=2;
 int high=2;
 for(int i=3;i<=N;++i){
  int x=a[i-2],y=a[i-1],z=0,lo=M+1;
  while(y>1){
   int p=spf[y];
   z=max(z,below(p,(x-1)/p));
   if(!z)lo=min(lo,above(p));
   do y/=p;while(y%p==0);
  }
  if(!z)z=lo;
  assert(z<=M&&z>1&&!pos[z]&&gcd(z,a[i-1])>1);
  pos[z]=i;a[i]=z;high=max(z,high);
  if(i<=80)cout<<z<<" ";
  if(i%1000000==0)cout<<"\nN "<<i<<" high "<<high<<endl;
 }
 // All suffix minima through 1% of the sample maximum, plus parity-specific minima.
 for(int parity:{0,1,2}){
  int low=M+1;
  for(int i=N;i>=3;--i){
   if(parity<2&&i%2!=parity)continue;
   if(a[i]>=low)continue;
   low=a[i];
   if(i+3>N || low>N/10)continue;
   cout<<"S "<<parity<<" "<<i<<" "<<a[i-1]<<" "<<low<<" "<<a[i+1]<<" "<<a[i+2]<<" "<<a[i+3]<<" "<<spf[low]<<"\n";
  }
 }
 // For each prime p, how many multiples of p are consumed before the first rise via p?
 vector<int> visits(M+1);
 for(int i=2;i<N;++i){
  int y=a[i];
  while(y>1){
   int p=spf[y];
   if(visits[p]>=0){
    ++visits[p];
    if(a[i-1]<a[i+1]){
     if(visits[p]>=50)cout<<"L "<<p<<" "<<visits[p]<<" "<<i<<" "<<a[i-1]<<" "<<a[i]<<" "<<a[i+1]<<"\n";
     visits[p]=-1;
    }
   }
   do y/=p;while(y%p==0);
  }
 }
 for(int p=2;p<=M;++p)if(visits[p]>=50)cout<<"U "<<p<<" "<<visits[p]<<"\n";
}
