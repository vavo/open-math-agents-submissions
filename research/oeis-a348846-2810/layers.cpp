#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using L=long long;
int main(){
 constexpr int P=503,N=1080000000;
 vector<int> g(N/P+1);
 for(int i=2;i<=N/P;i++)if(!g[i])
  for(int j=i;j<=N/P;j+=i)g[j]=i;
 vector<unsigned char> layer(N+1);
 cout<<"depth p forced possible firstPossibleAboveCube lastPossible ambiguous"<<endl;
 for(int d=0;d<=12;d++){
  int bad=0;
  for(int p=P;p*p<=N;p+=2)if(g[p]==p){
   L cube=L(p)*p*p;
   int lo=0,hi=0,first=0,last=0,unc=0,forced=0,possible=0;
   for(int t=1;t<=N/p;t++){
    int i=p*t,q=g[t];
    if(q<=p){
     int mark=(lo>0?2:hi>0?1:0);
     if(d&&layer[i]!=1)assert(layer[i]==mark);
     layer[i]=mark;
     unc+=(mark==1);
     if(!lo){
      if(i>cube&&!first)first=i;
      last=i;
     }
     if(t%p==0){lo=max(lo,1);hi=max(hi,1);}
     else if(!lo){lo=hi==0;hi=max(1,hi-1);}
     else{lo--;hi--;}
    }else if(g[t/q]<=p){
     int u=p*(t/q);
     int v=u<q?(u%2==0?2:0):d?layer[i]:1;
     lo+=(v==2);hi+=(v!=0);
     if(i<cube&&u>q){forced+=v==2;possible+=v!=0;}
    }
   }
   if(cube<=N){
    cout<<d<<" "<<p<<" "<<forced<<" "<<possible<<" "<<first<<" "<<last<<" "<<unc<<"\n";
    bad+=first!=0;
   }
  }
  cout<<"summary "<<d<<" "<<bad<<endl;
  if(!bad)break;
 }
}
