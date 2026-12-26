#include <cstdint>
#include <cstdio>
#include <vector>
#include <cmath>
#include <algorithm>
#include <omp.h>
using namespace std;
using U=uint64_t;
constexpr U L=400000001,H=2147483647;
struct Prime {U p,inv,lim;};
vector<Prime> small;
vector<unsigned> primes;
vector<U> costs;
U mul(U x,U y,U n){return __uint128_t(x)*y%n;}
bool cert(U u){
    if(u<=1)return true;
    u>>=__builtin_ctzll(u);
    if(u%4==3)return false;
    for(auto r:small){
        if(u*r.inv<=r.lim){
            bool odd=false;
            do{odd=!odd;u*=r.inv;}while(u*r.inv<=r.lim);
            if(odd&&r.p%4==3)return false;
        }
    }
    if(u<1009*1009)return true;
    // Only a verified square root of -1 is used as a positive shortcut.
    U a=(u%8==5?2:3),x=1,d=u-1;
    d>>=__builtin_ctzll(d);
    for(U e=d;e;e>>=1,a=mul(a,a,u))if(e&1)x=mul(x,a,u);
    for(int j=0;j<__builtin_ctzll(u-1);j++){
        if(x==u-1)return j>0;
        if(x==1)return false;
        x=mul(x,x,u);
    }
    return false;
}
using Mask=__uint128_t;
struct Filter {
    U mod;
    vector<Mask> mask;
    void init(U m){
        mod=m;mask.assign(m,0);
        for(U i=0;i<m;i++)for(int j=0;j<(int)costs.size();j++){
            U r=(i*i+m-costs[j]%m)%m;
            if((m==64 ? (r&&((r>>__builtin_ctzll(r))%4==3) && r!=32) :
               (r&&r%U(sqrt(m))==0)))mask[i]|=Mask(1)<<j;
        }
    }
};
bool slow(U x){
    for(U p=2;p*p<=x;p=p==2?3:p+2){
        if(x%p)continue;
        int v=0;
        do{x/=p;++v;}while(x%p==0);
        if(p%4==3&&v%2)return false;
    }
    return x%4!=3;
}
int main(){
    double t=omp_get_wtime();
    for(U p=3;p<1000;p+=2){
        bool prime=true;
        for(U j=3;j*j<=p;j+=2)if(p%j==0){prime=false;break;}
        if(!prime)continue;
        U inv=1;
        for(int k=0;k<6;k++)inv*=2-p*inv;
        small.push_back({p,inv,~U(0)/p});
    }
    for(U x=1;x<=H;x*=4){
        if(x==1)costs.push_back(x*x);
        if(2*x*x<=H*H)costs.push_back(2*x*x);
    }
    for(U y=2;y<=H;y*=4)for(U q=32;q*y<=H+15*y;q*=4){
        U x=y*(q-15);
        if(x*x+y*y<=H*H)costs.push_back(x*x+y*y);
    }
    sort(costs.begin(),costs.end());
    if(costs.size()>=128)return 3;
    vector<Filter> f;
    for(U p:{8,7,11,19,23,31,43,47,59,67,71,79,83}){
        f.emplace_back();f.back().init(p*p);
    }
    printf("costs %zu\n",costs.size());fflush(stdout);
    for(U lo=L;lo<=H;lo+=50000000){
        U hi=min(H+1,lo+50000000);
        U minscore=~U(0),miss=0,deep=0,latest=0;
        #pragma omp parallel for num_threads(6) schedule(dynamic,8192) reduction(+:miss,deep) reduction(min:minscore) reduction(max:latest)
        for(U n=lo+2;n<hi;n+=4){
            Mask banned=0;
            for(auto &e:f)banned|=e.mask[n%e.mod];
            Mask subset=~banned & ((Mask(1)<<costs.size())-1);
            U nr=__builtin_popcountll(U(subset))+__builtin_popcountll(U(subset>>64));
            minscore=min(minscore,(nr<<32)+n);
            bool hit=false;
            for(Mask z=subset;z;z&=z-1){
                int j=U(z)?__builtin_ctzll(U(z)):64+__builtin_ctzll(U(z>>64));
                U c=costs[j];
                if(c>n*n)break;
                if(cert(n*n-c)){hit=true;break;}
            }
            if(hit)continue;
            deep++;
            for(U c:costs)if(c<=n*n&&slow(n*n-c)){hit=true;break;}
            if(!hit){miss++;latest=max(n,latest);}
        }
        printf("through %lu deep %lu coarseMin %lu at %u misses %lu latest %lu elapsed %.1f\n",
               hi-1,deep,minscore>>32,unsigned(minscore),miss,latest,omp_get_wtime()-t);fflush(stdout);
        if(miss)break;
    }
}
