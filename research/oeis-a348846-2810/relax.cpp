#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using I=long long;
struct Range{
 int lo=0,hi=0;
 void take(bool special){
  if(special){lo=max(lo,1);hi=max(hi,1);}
  else if(lo==0){lo=hi==0;hi=max(1,hi-1);}
  else{--lo;--hi;}
 }
};
int main(){
 constexpr int P=997;
 constexpr int N=1080000000;
 vector<int> g(N/P+1);
 for(int i=2;i<=N/P;i++)if(!g[i])
  for(int j=i;j<=N/P;j+=i)g[j]=i;
 // Each incoming bit whose upstream coindex exceeds its base is independent
 // at the last level. Earlier levels propagate only reachable intervals.
 vector<unsigned char> layer(N+1);
 for(int pass=0;pass<5;pass++){
  int avail=0,must=0,chosen=0;
  for(int q=1001;q*q<=N;q+=2)if(g[q]==q){
   Range reach,greedy;
   for(int t=1;t<=N/q;t++){
    int r=g[t],i=q*t;
    if(r<=q){
     layer[i]=(reach.lo>0?2:reach.hi>0?1:0);
     if(r==P){
      if(i<I(P)*P*P&&t>q){avail++;must+=reach.lo>0;chosen+=greedy.lo>0;}
      greedy.hi=greedy.lo;
      // Mark the chosen indicator without changing the reachability bits.
      if(greedy.lo)layer[i]|=4;
     }
     reach.take(t%q==0);
     greedy.take(t%q==0);
    }else if(g[t/r]<=q){
     int u=q*(t/r);
     int inc=u<r?(u%2==0?2:0):pass==0?1:(layer[i]&3);
     assert(inc<=2);
     reach.lo+=(inc==2);reach.hi+=(inc!=0);
     greedy.lo+=(inc==2);greedy.hi+=(inc!=0);
    }
   }
  }
  int last=0,first=0,ext=0,b=0;
  for(int t=1;t<=N/P;t++){
   int r=g[t],i=P*t;
   if(r<=P){
    if(!b){
     last=i;if(i>I(P)*P*P&&!first)first=i;
     b=1;
    }else if(t%P)b--;
   }else if(g[t/r]<=P){
    int u=P*(t/r);
    bool hit=u<r?u%2==0:bool(layer[i]&4);
    if(hit)ext++,b++;
   }
  }
  cout<<pass<<" "<<avail<<" "<<must<<" "<<chosen<<" "<<first<<" "<<last<<" "<<ext<<" "<<b<<endl;
 }
}
