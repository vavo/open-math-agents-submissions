#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <algorithm>
#include <vector>
#include <cmath>
#include <omp.h>
using namespace std;
using L=uint64_t;
L p(L a){return a*(3*a-1)/2;}
int main(){
    constexpr L block=1<<24,N=1ull<<36;
    auto table=(L*)calloc(N/64,sizeof(L));
    if(!table)return 3;
    double t0=omp_get_wtime();
    #pragma omp parallel for schedule(dynamic) num_threads(6)
    for(L lo=0;lo<N;lo+=block){
        for(L a=0;2*p(a)<lo+block;a++){
            L x=p(a),b=a;
            if(2*x<lo){
                b=L(sqrt((lo-x)*2./3));
                while(p(b)+x<lo)b++;
            }
            for(L v=x+p(b);v<lo+block;v+=3*b+1,b++)
                table[v>>6]|=1ull<<(v&63);
        }
    }
    printf("marked %lu in %.1f seconds\n",N,omp_get_wtime()-t0);fflush(stdout);
    vector<L> shifts;
    for(L i=1;i<N;i*=3)for(L j=i;i+j<N;j*=3)shifts.push_back(i+j);
    sort(shifts.begin(),shifts.end());
    L low[4]={},last[4]={};
    constexpr L stride=1ull<<32;
    for(L start=1200000000;start<N;start+=stride){
        L end=min(N,start+stride);
        #pragma omp parallel for schedule(dynamic,64) num_threads(6) reduction(+:low[:4]) reduction(max:last[:4])
        for(L lo=start;lo<end;lo+=64){
            L a=0,b=0,c=0,d=0;
            for(L s:shifts){
                if(s>lo+63)break;
                L h=lo+63-s,k=h>>6,r=(h+1)&63;
                L v=r?((k?table[k-1]:0)>>r | table[k]<<(64-r)):table[k];
                d|=c&v;c|=b&v;b|=a&v;a|=v;
                if(!~d)break;
            }
            for(L m=~d;m;m&=m-1){
                int j=__builtin_ctzll(m);
                int w=((a>>j)&1)+((b>>j)&1)+((c>>j)&1);
                low[w]++;last[w]=max(last[w],lo+j);
            }
        }
        printf("through %lu, seconds %.1f",end-1,omp_get_wtime()-t0);
        for(int i=0;i<4;i++)printf(" %d=%lu@%lu",i,low[i],last[i]);
        puts("");fflush(stdout);
        if(low[0])break;
    }
}
