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

 int h=2;
 for(int i=3;i+4<=N;++i){
  int z=a[i],q=a[i-1];if(z<=h)continue;
  int g=z-h,j=z/q;
  if(spf[q]==q&&g>j&&q>j){
   int t=i,count=0,step=0,f=0,peak=0;
   while(t+2<=N&&a[t]>h&&a[t]<=z){
    int cut=a[t+1];
    peak=max(peak,spf[cut]);
    step=max(step,a[t]-a[t+2]);
    count++;if(spf[cut]==cut&&!f)f=count;t+=2;
   }
   cout<<"G "<<i<<" "<<q<<" "<<j<<" "<<g<<" "<<a[i+1]<<" "<<z-a[i+2]<<" "<<count<<" "<<step<<" "<<f<<" "<<peak<<" "<<a[t]<<" "<<a[t-1]<<endl;
  }
  h=z;
 }
}
