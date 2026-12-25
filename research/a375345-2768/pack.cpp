#include <bits/stdc++.h>
using namespace std;
using ll=long long;
const int N=16000000,U=8*N;
vector<int> spf(U);
int fac(int x){if(x<U)return spf[x]?spf[x]:x;for(int d=3;1LL*d*d<=x;d+=2)if(x%d==0)return d;return x;}
int main(){
 for(int i=3;i*i<U;i+=2)if(!spf[i])for(int j=i*i;j<U;j+=2*i)if(!spf[j])spf[j]=i;
 double phase=0,dens=0;int best=0,wide=0; ll pairs=0,r3=0,raw=0,bad=0;
 vector<array<int,3>> v;
 for(int n=2;n<=N;n++){
  int t=2*n-1,r=n;v.clear();
  int repeated=0;
  while(1){
   int u=0;
   for(int m=t;m>1;){
    int p=fac(m);u=max(u,(r-1)/p*p);
    do m/=p;while(m%p==0);
   }
   if(!u)break;
   int g=gcd(t,u);assert(g>1&&g>=r-u);
   int h=1;
   for(int j=int(v.size())-2;j>=0;j--){
    int c=gcd(v[j][2],g);
    if(c==1)continue;
    int gain=t-v[j][0]-v[j][2]+1,dist=v[j][1]-u;
    assert(gain%c==1&&dist%c==0&&gain>=c+1);
    assert(gain%2==0);
    h=lcm(h,c);pairs++;
    if(dist==c)r3++;
    if(gain==c+1&&dist==c)raw++;
    if(h==g)break;
   }
   if(h==g)repeated+=g-1;
   v.push_back({t,u,g});t+=g-1;r=u;
  }
  if(fac(t)!=t){cout<<"counterexample "<<n<<" "<<t<<endl;bad++;}
  double rho=double(t)/r,beta=double(repeated)/n;
  if(rho>phase||beta>dens||int(v.size())>best){
    phase=max(rho,phase);dens=max(beta,dens);best=max(best,int(v.size()));
    cout<<n<<" A "<<t<<" phase "<<rho<<" repeated "<<beta<<" jumps "<<v.size()<<" :";
    for(auto [s,u,g]:v)cout<<" "<<u<<"/"<<g;
    cout<<endl;
  }
 }
 cout<<"max "<<phase<<" repeat "<<dens<<" jumps "<<best<<" pairs "<<pairs<<" single "<<r3<<" tight "<<raw<<" composite "<<bad<<endl;
}
