#include <cstdio>
#include <cstdint>
#include <vector>
using L=unsigned long long;
L mul(L a,L b,L n){return (__uint128_t)a*b%n;}
L power(L x,L n){
    L y=1,b=3;
    for(;x;x>>=1,b=mul(b,b,n))if(x&1)y=mul(y,b,n);
    return y;
}
int main(){
    constexpr L limit=100000000;
    std::vector<bool> composite(limit+1);
    for(L k=2;k*k<=limit;k++)if(!composite[k])
        for(L j=k*k;j<=limit;j+=k)composite[j]=true;
    L tested=0;
    for(L p=7;p<=limit;p+=4)if(!composite[p]){
        tested++;
        if(power(p-1,p*p)==1)printf("exception %llu\n",p);
    }
    printf("checked %llu primes 7..%llu congruent to 3 modulo 4\n",tested,limit);
}
