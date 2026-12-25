#include <bits/stdc++.h>
using namespace std;
using ll=long long;
const int N=16000000,U=8*N;
vector<int> spf(U);
int fac(int x){if(x<U)return spf[x]?spf[x]:x;for(int d=3;1LL*d*d<=x;d+=2)if(x%d==0)return d;return x;}
int main(){
 for(int i=3;i*i<U;i+=2)if(!spf[i])for(int j=i*i;j<U;j+=2*i)if(!spf[j])spf[j]=i;

 int ma[10]={};long long cnt[10]={};int top[21]={},topgap[21]={};
 int stairs[25]={};int last[25]={};
 for(int n=2;n<=N;n++){
  int t=2*n-1,r=n,count=0;
  int prevA=0,prevB=0;
  while(1){
   int u=0;
   for(int m=t;m>1;){
    int p=fac(m);u=max(u,(r-1)/p*p);
    do m/=p;while(m%p==0);
   }
   if(!u)break;
   int g=gcd(t,u),a=t/g,b=u/g;
   if(prevA){
    long long gap=r-u;
    assert(((prevA+1)*gap-prevB)%g==0);
    assert((a*gap-b)%(r/prevB)==0);
   }
   if(t>=3*u){
    cnt[min(t/u,9)]++;
    if(n>ma[min(t/u,9)])cout<<"slope "<<t/u<<" n "<<n<<" k "<<count<<" r "<<u<<" g "<<g<<" t "<<t<<endl;
    ma[min(t/u,9)]=n;
   }
   for(int j=0;j<21;j++){
    if(t-2*u>=max(1,u>>j))top[j]=n;
    if((r-u)>=max(1,u>>j))topgap[j]=n;
   }
   if(b<=24){stairs[b]++;last[b]=n;}
   t+=g-1;r=u;count++;prevA=a;prevB=b;
  }
 }
 for(int j=2;j<=8;j++)cout<<"ge "<<j<<" "<<ma[j]<<" count "<<cnt[j]<<endl;
 for(int j=0;j<21;j++)cout<<"deficit 2^-"<<j<<" "<<top[j]<<" clock "<<topgap[j]<<endl;
 for(int j=1;j<=24;j++)cout<<"denom "<<j<<" "<<last[j]<<" hits "<<stairs[j]<<endl;
}
