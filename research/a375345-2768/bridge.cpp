#include<bits/stdc++.h>
using namespace std;
const int M=28000000, U=M*10;
vector<unsigned short> pf(U/2);
int factor(int t){
 if(t<U)return pf[t/2]?pf[t/2]:t;
 for(int j=3;1LL*j*j<=t;j+=2)if(t%j==0)return j;
 return t;
}
int next_tick(int t,int r){
 int a=0;
 while(t>1){
  int p=factor(t);a=max(a,r-r%p);
  if(a==r)break;
  do t/=p;while(t%p==0);
 }
 return a;
}
int main(){
 for(int p=3;p*p<U;p+=2)if(!pf[p/2])for(int i=p*p;i<U;i+=p*2)if(!pf[i/2])pf[i/2]=p;
 int hit[3]={},prim[3]={},latest[3]={},keep[3]={},bad=0;
 vector<pair<int,int>> w;
 for(int R=1;R<=M;R++)for(int e=1-(R&1);e<=2;e+=2){
  int t=3*R+e,r=R;w.clear();
  int win=0;
  while(1){
   int k=next_tick(t,r);
   if(k==0)break;
   if(t>=5*k&&!win)win=t;
   int g=gcd(t,k);assert(g>=3);
   w.emplace_back(k,g);
   t+=g-1;r=k-1;
  }
  bool fail=factor(t)!=t;
  if(fail){bad++;cout<<"BAD "<<R<<" e "<<e<<" final "<<t<<endl;}
  if(!win)continue;
  hit[e]++;latest[e]=R;
  if(e==0&&R%30!=3&&R%30!=13)continue;
  keep[e]++;
  if(keep[e]<=16||fail||R>10000){
   cout<<"start "<<R<<" e "<<e<<" window "<<win<<" output "<<t<<" jumps";
   for(auto [k,g]:w)cout<<" "<<k<<"/"<<g;cout<<endl;
  }
 }
 for(int e=0;e<3;e++)cout<<"offset "<<e<<" total "<<hit[e]<<" after filter "<<keep[e]<<" max "<<latest[e]<<endl;
 cout<<"bad "<<bad<<endl;
}
