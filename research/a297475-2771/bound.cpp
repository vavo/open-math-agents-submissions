#include <algorithm>
#include <vector>
#include <cstdio>
#include <cmath>
#include <numeric>
#include <omp.h>
using namespace std;
using ll=long long;
const int K=250000000;
const int B=1<<18;
struct Record{int lo,hi,n;};
struct Hit{double ratio;int k;};
Record f[K+1];
void dump(const char* name,int k){ Record t=f[k];printf("%s k=%d count=%d min=%d max=%d range=%.12f..%.12f\n",name,k,t.n,t.lo,t.hi,1.*t.lo/k,1.*t.hi/k); }
int main(){
 vector<int> primes;
 for(int p=2;(ll)p*p<=8*K;p++){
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
       if((ll)p*p>s+l)break;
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
 int stats[4]={},cnt=0,maxk=1,direct=0,excess=0,bad=0;
 for(int k=1;k<=K;k++){
    auto [a,b,c]=f[k]; if(!c)continue;
    if(b==2LL*a){
       cnt++;
       if(c==2 && (ll)a*maxk>(ll)f[maxk].lo*k)maxk=k;
       if(c==2 && 3LL*a>5LL*k) {if(excess++<8)dump("EXCESS",k);}
       if(c!=2&&(!(c%2)||(!(a%5)&&c%4!=1))) {if(direct++<8)dump("DIRECT",k);}
    }else if(b<2LL*a){
       if(stats[c%4]++<6)dump("SECONDARY",k);
       if(c%4 || 9LL*b<=35LL*k){if(bad++<20)dump("BAD",k);}
    }
 }
 printf("K=%d qualifying=%d direct=%d excess=%d secondaryByMod4=%d,%d,%d,%d bad=%d\n",K,cnt,direct,excess,stats[0],stats[1],stats[2],stats[3],bad);
 dump("max ratio at size two",maxk);
}
