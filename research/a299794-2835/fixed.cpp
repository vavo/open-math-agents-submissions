#include <cstdint>
#include <cstdio>
#include <vector>
#include <cmath>
#include <algorithm>
#include <omp.h>
using namespace std;
using U=uint64_t;
constexpr U L=60000001,H=400000000;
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
bool exact(U u){
    if(!u)return true;
    for(U p:primes){
        if(p*p>u)break;
        if(u%p)continue;
        int v=0;
        do{u/=p;v++;}while(u%p==0);
        if((v&1)&&p%4==3)return false;
    }
    return u%4!=3;
}
int main(){
    double start=omp_get_wtime();
    vector<bool> composite(H+1);
    for(U p=2;p<=H;p++)if(!composite[p]){
        primes.push_back(p);
        if(p*p<=H)for(U j=p*p;j<=H;j+=p)composite[j]=true;
        if(p>2&&p<=1000){
            U inv=1;
            for(int i=0;i<6;i++)inv*=2-p*inv;
            small.push_back({p,inv,~U(0)/p});
        }
    }
    vector<unsigned char> bad(2*H+1);
    for(U p:primes)if(p%4==3){
        for(U q=p;q<=2*H;q*=p*p){
            U ctr=0;
            for(U j=q;j<=2*H;j+=q){
                if(++ctr==p){ctr=0;continue;}
                bad[j]=1;
            }
            if(q>2*H/p/p)break;
        }
    }
    // The product shortcut below uses only n+4^i <= 2H. For values >H
    // a large odd prime >H cannot divide except when equal to that value.
    for(U j=H+1;j<=2*H;j++)if(j%4==3)bad[j]=1;
    for(U x=1;x<=H;x*=4){
        costs.push_back(x*x);
        if(2*x*x<=H*H)costs.push_back(2*x*x);
    }
    for(U y=2;y<=H;y*=4)for(U q=32;q*y<=H+15*y;q*=4){
        U x=y*(q-15);
        if(x*x+y*y<=H*H)costs.push_back(x*x+y*y);
    }
    sort(costs.begin(),costs.end());
    printf("costs %zu prime count %zu\n",costs.size(),primes.size());fflush(stdout);
    for(U l=L;l<=H;l+=5000000){
        U h=min(H+1,l+5000000),left=0,slow=0,missing=0,first=H+1;
        #pragma omp parallel for num_threads(6) schedule(dynamic,8192) reduction(+:left,slow,missing) reduction(min:first)
        for(U n=l;n<h;n++){
            if(n%4==0)continue;
            bool ok=false;
            for(U x=1;x<=n;x*=4)if(!bad[n-x]&&!bad[n+x]){ok=true;break;}
            if(ok)continue;
            left++;
            for(U c:costs){
                if(c>n*n)break;
                if(cert(n*n-c)){ok=true;break;}
            }
            if(ok)continue;
            slow++;
            for(U c:costs){
                if(c>n*n)break;
                if(exact(n*n-c)){ok=true;break;}
            }
            if(!ok){missing++;first=min(first,n);}
        }
        printf("%lu..%lu remaining %lu exact %lu missing %lu first %lu elapsed %.1f\n",l,h-1,left,slow,missing,first,omp_get_wtime()-start);fflush(stdout);
        if(missing)break;
    }
}
