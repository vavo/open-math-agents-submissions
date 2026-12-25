#include <algorithm>
#include <vector>
#include <cstdio>
#include <cmath>
#include <numeric>
#include <omp.h>
using namespace std;
using ll=long long;
const int K=36000000;
const int B=1<<18;
struct Record{int lo,hi,n;};
struct Hit{double ratio;int k;};
Record f[K+1];
void dump(const char* name,int k){ Record t=f[k];printf("%s k=%d count=%d min=%d max=%d range=%.12f..%.12f\n",name,k,t.n,t.lo,t.hi,1.*t.lo/k,1.*t.hi/k); }
int main(){
 vector<int> primes;
 for(int p=2;p*p<=8*K;p++){
    bool ok=true;for(int q:primes){if(q*q>p)break;if(p%q==0){ok=false;break;}}
    if(ok)primes.push_back(p);
 }
 // Each batch merges under a single lock so no concurrent modifications of a fiber.
 #pragma omp parallel num_threads(6)
 {
 vector<int> left(B),phi(B);
 #pragma omp for schedule(dynamic,1)
 for(int s=1;s<=8*K;s+=B){
    int l=min(B,8*K+1-s);
    for(int i=0;i<l;i++)left[i]=phi[i]=s+i;
    for(int p:primes){
       if(p*p>s+l)break;
       for(int i=(p-s%p)%p;i<l;i+=p){
          phi[i]-=phi[i]/p;do{left[i]/=p;}while(left[i]%p==0);
       }
    }
    for(int i=0;i<l;i++)if(left[i]>1)phi[i]-=phi[i]/left[i];
    #pragma omp critical
    for(int i=0;i<l;i++)if(phi[i]<=K){
       Record &a=f[phi[i]];
       if(!a.n||a.lo>s+i)a.lo=s+i;
       if(a.hi<s+i)a.hi=s+i;
       a.n++;
    }
 }
 }
 vector<Hit> prim[3];vector<int> sec[4];
 for(int k=1;k<=K;k++){
    auto [a,b,c]=f[k]; if(!c)continue;
    if(b==2*a){
       prim[c==2?0:a%5?1:2].push_back({double(a)/k,k});
       if(c!=2&&(!(c%2)||(!(a%5)&&c%4!=1)))dump("DIRECT",k);
    }else if(b<2*a)sec[c%4].push_back(k);
 }
 for(int j=0;j<3;j++){
    auto &v=prim[j];sort(v.begin(),v.end(),[](Hit a,Hit b){return a.ratio<b.ratio;});
    printf("primary %d size=%zu\n",j,v.size());
    for(int i=1;i<=min(3,(int)v.size());i++)dump("max",v[v.size()-i].k);
 }
 for(int c=0;c<4;c++){
    auto &v=sec[c];
    sort(v.begin(),v.end(),[](int a,int b){return (ll)f[a].hi*b<(ll)f[b].hi*a;});
    printf("secondary %d size=%zu\n",c,v.size());
    for(int i=0;i<min(4,(int)v.size());i++)dump("min",v[i]);
    for(int j=0;j<3;j++){
       if((!j&&c%2)||(j==1&&c%2==0)||(j==2&&!c))continue;
       ll lowest=1LL<<62;int count=0,besta=0,bestb=0;
       for(int k:v){
          auto &w=prim[j];
          auto it=upper_bound(w.begin(),w.end(),k,[](int k,Hit a){return (ll)f[k].hi*a.k < 2LL*k*f[a.k].lo;});
          if(it==w.end())break;
          if((ll)f[k].lo*it->k<=(ll)f[it->k].lo*k)continue;
          count++;
          for(int t=0;t<60&&it!=w.end()&&(ll)f[k].lo*it->k>(ll)f[it->k].lo*k;t++,it++){
             ll l=lcm<ll>(k,it->k);
             if(l<lowest)lowest=l,besta=it->k,bestb=k;
          }
       }
       printf("c=%d primary=%d compatible=%d\n",c,j,count);
       if(besta){dump("primary",besta);dump("secondary",bestb);printf("lcm=%lld\n",lowest);}
    }
 }
}
