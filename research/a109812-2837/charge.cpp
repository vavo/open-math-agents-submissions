#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cassert>
#include <vector>
#include <algorithm>
using namespace std;
using U=uint64_t;
using I=uint32_t;
struct available {
 I base;vector<U> a;
 U mask[64]={};
 available(I width):base(width/64),a(2*base,~U(0)){
  for(int i=0;i<64;i++)for(int j=0;j<64;j++)if(!(i&j))mask[i]|=U(1)<<j;
  erase(0);
 }
 bool has(I y){return (a[base+(y>>6)]>>(y&63))&1;}
 void erase(I y){
  I k=base+(y>>6);
  a[k]&=~(U(1)<<(y&63));
  for(k>>=1;k;k>>=1){
   U v=a[2*k]|a[2*k+1];if(v==a[k])break;a[k]=v;
  }
 }
 I first(I k,I w,I avoid,U bits){
  if(!(a[k]&bits))return 0;
  if(w==1)return (k-base)*64+__builtin_ctzll(a[k]&bits);
  w>>=1;
  I lo=first(2*k,w,avoid,bits);
  if(lo||(avoid&w))return lo;
  return first(2*k+1,w,avoid,bits);
 }
 I choose(I x){return first(1,base,x>>6,mask[x&63]);}
};
int main(){
 constexpr int K=24;
 available s(1u<<(K+1));
 vector<I> ord(1u<<K),load(1u<<K),multi(1u<<K),ctr(1u<<K),pairload(1u<<K);
 I u=0,x=0,m=0,nc=0,mp=0,mq=0,mc=0,hard=0,late=0,past=0;
 U total=0;
 I hist[48]={};
 for(I j=1;;j++){
  I y=s.choose(x);
  if(!(y&(y-1))&&y>=512){
    printf("%d %u cost %llu peak %u multi %u pair %u core %u fresh %u late %u past %u hist",__builtin_ctz(y),j,(unsigned long long)total,m,mp,mq,mc,nc,late,past);
    for(int d=1;d<24&&hist[d];d++)printf(" %u",hist[d]);puts("");fflush(stdout);
    if(y==1u<<K)break;
  }
  ord[y]=j;
  if(u>y){
    I delta=y&~u;
    I deg=__builtin_popcount(delta);
    hist[deg]++;total+=deg;
    mc=max(mc,++ctr[u&y]);
    I latest=0,tt=0,lbest=~0u;
    for(I q=delta;q;q&=q-1){
      I w=y^(q&-q);
      assert(!s.has(w));
      m=max(m,++load[w]);
      if(deg>=2)mp=max(mp,++multi[w]);
      latest=max(latest,ord[w]);
      if(ord[w]>tt)tt=ord[w];
      lbest=min(lbest,pairload[w]);
    }
    if(deg>=2){
      I chosen=0;
      for(I q=delta;q;q&=q-1){
       I w=y^(q&-q);if(pairload[w]==lbest&&ord[w]>=ord[chosen])chosen=w;
      }
      mq=max(mq,++pairload[chosen]);
      nc+=lbest==0;
      late+=2*latest>=j;
      past+=2*latest<j;
    }
  }
  s.erase(y);u=x;x=y;
 }
}
