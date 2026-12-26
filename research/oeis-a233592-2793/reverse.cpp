#include <algorithm>
#include <cassert>
#include <cstdio>
#include <numeric>
#include <vector>
using namespace std;
using I = long long;
using Z = __int128;
constexpr int N=2048;
vector<int> primes;
I sf(I n) {
    I a=1;
    for(I p:primes) {
        if(p*p>n)break;
        bool parity=false;
        while(n%p==0) {n/=p;parity=!parity;}
        if(parity)a*=p;
    }
    return a*n;
}
int main(){
    vector<bool> composite(N*N+2);
    for(int i=2;i<=N*N+1;i++)if(!composite[i]){
        primes.push_back(i);
        for(I x=I(i)*i;x<=N*N+1;x+=i)composite[x]=true;
    }
    I scanned=0,integral=0,small=0;
    #pragma omp parallel for schedule(dynamic,8) num_threads(6) reduction(+:scanned,integral,small)
    for(I B=2;B<=N;B++){
        vector<I> divs;
        for(I C=1;C<B;C++){
            I d=B-C,M=C*C*(2*B-C),n=M;
            divs.clear();divs.push_back(1);
            for(I p:primes){
                if(p*p>n)break;
                if(n%p)continue;
                int len=divs.size();
                for(I s=p;n%p==0;s*=p){
                    n/=p;
                    for(int i=0;i<len;i++)divs.push_back(s*divs[i]);
                }
            }
            if(n>1)for(int i=int(divs.size())-1;i>=0;i--)divs.push_back(n*divs[i]);
            scanned+=divs.size();
            for(I J:divs){
                if((J+C)%d)continue;
                I R=M/J;
                if((R+B*C)%d)continue;
                I A=(R+B*C)/d,h=(J+C)/d;
                if(gcd(A,B)!=1||h*A%C)continue;
                I t=h*A/C,q=t+h;
                assert(q<=B*B*B*B&&Z(q)*(t*B+(t+1)*A)==Z(t)*t*(A+2*B));
                integral++;
                I L=min(A/B+1,t);
                I a=sf(q),b=sf(q+4),g=gcd(a,b);
                Z D=Z(a/g)*(b/g);
                if(D>=Z(L+1)*(L+1))continue;
                small++;
                printf("%lld %lld %lld %lld %lld %lld\n",B,A,t,q,L,I(D));
            }
        }
    }
    fprintf(stderr,"totals %lld %lld %lld\n",scanned,integral,small);
}
