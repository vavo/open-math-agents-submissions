#include <algorithm>
#include <cstdio>
#include <vector>
#include <numeric>
#include <array>
#include <cmath>
#include <omp.h>
using namespace std;
using I=long long;
using U=__uint128_t;
using B=unsigned long long;
struct V{I a,b;};
int main(){
 vector<V> v;
 for(I m=2;m<=860;m++)for(I n=(m%2)+1;n<m;n+=2)
 if(gcd(m,n)==1)v.push_back({m*m-n*n+2*m*n,abs(m*m-n*n-2*m*n)});
 int N=v.size(),w=(N+63)/64;
 printf("RAYS %d\n",N);fflush(stdout);
 int primes[]={7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67};
 vector<vector<vector<B>>> masks;
 vector<vector<int>> r;
 for(int p:primes){
  vector<vector<B>> m(p+1,vector<B>(w));
  vector<int> y;
  vector<bool> sq(p);
  for(int j=0;j<p;j++)sq[2*j*j%p]=true;
  for(int j=0;j<N;j++){
   I a=v[j].a%p,b=v[j].b%p;
   int t=0;while(t<p&&t*b%p!=a)t++;
   y.push_back(t);
   for(I i=0;i<p;i++)if(sq[(i*i*b*b+a*a)%p])m[i][j/64]|=1ULL<<(j%64);
   if(sq[b*b%p])m[p][j/64]|=1ULL<<(j%64);
  }
  masks.push_back(move(m));r.push_back(move(y));
 }
 vector<array<I,3>> out;
 #pragma omp parallel for num_threads(6) schedule(dynamic,64)
 for(int i=0;i<N;i++){
   const B* ptr[16];for(int k=0;k<16;k++)ptr[k]=masks[k][r[k][i]].data();
   for(int t=0;t<=i/64;t++){
    B bits=ptr[0][t]&ptr[1][t]&ptr[2][t]&ptr[3][t]&ptr[4][t]&ptr[5][t];
    for(int k=6;k<16&&bits;k++)bits&=ptr[k][t];
    while(bits){
     int j=t*64+__builtin_ctzll(bits);bits&=bits-1;
     if(j>=i)continue;
     I a=v[i].a*v[j].b,b=v[i].b*v[j].a,c=v[i].b*v[j].b;
     U h=((U)a*a+(U)b*b)/2;
     I u=(I)sqrt((double)h);
     if((U)u*u!=h&&(U)(u+1)*(u+1)!=h)continue;
     I g=gcd(gcd(a,b),c);
     array<I,3> tri={c/g,min(a,b)/g,max(a,b)/g};
     #pragma omp critical
     out.push_back(tri);
    }
   }
 }
 sort(out.begin(),out.end());
 for(auto z:out)printf("T %lld %lld %lld\n",z[0],z[1],z[2]);
 printf("END %zu\n",out.size());
}
