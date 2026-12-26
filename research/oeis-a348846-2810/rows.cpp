#include <algorithm>
#include <iostream>
#include <cstdint>
#include <vector>
#include <cassert>
using namespace std;
using I=int64_t;
int main(){
 constexpr int P=1009;
 constexpr I N=I(P)*P*P;
 vector<int> g(N/3+1);
 for(int i=2;i<=N/3;i++)if(!g[i])
  for(int j=i;j<=N/3;j+=i)g[j]=i;
 vector<bool> marked(N+1);
 cout<<"p slots external direct innerEvenEligible innerEvenMarked innerOddEligible innerOddMarked fixed back last lastDeficit"<<endl;
 for(int p=32050;p>=3;p-=1)if(g[p]==p){
  I cube=I(p)*p*p;
  int slots=0,ext=0,direct=0,inner[2]={},got[2]={},fixed=0,back=0;
  I last=0,bad=0;
  for(int t=1;t<=N/p;t++){
   I now=I(t)*p;
   int r=g[t];
   if(r<=p){
    slots++;
    if(back==0){
     last=now;fixed++;back++;
     if(last>cube)cout<<"COUNTER "<<p<<" "<<now<<endl;
    }else{
     marked[now]=true;
     if(t%p)back--;
    }
   }else if(g[t/r]<=p){
    I u=I(t/r)*p;
    bool hit=(u<r?u%2==0:marked[now]);
    if(u<r)direct+=hit;
    else{inner[u%2]++;got[u%2]+=hit;}
    back+=hit;ext+=hit;
   }
   if(ext<slots)bad=now;
   if(now==cube)cout<<p<<" "<<slots<<" "<<ext<<" "<<direct<<" "<<inner[0]<<" "<<got[0]<<" "<<inner[1]<<" "<<got[1]<<" "<<fixed<<" "<<back<<" "<<last<<" "<<bad<<endl;
  }
  if(p<=P)cout<<"end "<<p<<" "<<last<<" "<<bad<<endl;
  if(p==3)assert(last==27);
  if(p==5)assert(last==90);
 }
}
