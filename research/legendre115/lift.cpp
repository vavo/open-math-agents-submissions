#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <set>
#include <vector>
#include <unordered_map>
#include <omp.h>
using namespace std;
using U=uint64_t;
using Row=array<signed char,23>;
constexpr int Q=10;
#include <immintrin.h>
unsigned char filterK[1<<24];
int hashK(U k){return (k*0x9e3779b97f4a7c15ull)>>40;}
U fast(const Row& b,int q){
 short a[40];
 for(int i=0;i<23;i++)a[i]=b[i];
 for(int i=0;i<16;i++)a[23+i]=b[i];
 __m256i z=_mm256_setzero_si256();
 #pragma GCC unroll 23
 for(int i=0;i<23;i++)z=_mm256_add_epi16(z,_mm256_mullo_epi16(_mm256_set1_epi16(a[i]),_mm256_loadu_si256((const __m256i*)(a+i+1))));
 alignas(32) short c[16];
 _mm256_store_si256((__m256i*)c,z);
 U k=q+1;
 for(int i=0;i<10;i++)k=k*64+(c[i]+124)/4;
 return k;
}
unordered_map<U,Row> table;
int corr(const Row& x,int d){
 int a=0;
 for(int i=0;i<23;i++)a+=x[i]*x[(i+d)%23];
 return a;
}
U key(const Row& x,int q,bool first){
 U k=q+1;
 for(int j=1;j<=10;j++){
  int c=corr(x,j);
  if(first)c=-10-c;
  if(abs(c)>23+8*q)return 0;
  k=k*64+(c+124)/4;
 }
 return k;
}
void gen(Row& a,int j,int sum,int q){
 if(q>22||q+3*(23-2*j+1)<22-Q)return;
 if(j==12){
  int t=22-q;
  if(sum!=-1||t<0||t>Q)return;
  U k=key(a,t,true);
  if(k&&t>=7){assert(table.emplace(k,a).second);filterK[hashK(k)]=1;}
  return;
 }
 for(int r=-5;r<=5;r+=2){
  a[j]=a[(23-j)%23]=r;
  int m=j==0?1:2;
  gen(a,j+1,sum+m*r,q+m*((r*r-1)/8));
 }
}
void patterns(set<Row>& out,Row& a,int q,int start){
 if(!q){
  for(int t=0;t<23;t++)if(a[t]>1){
   for(int s=1;s<23;s++)if(a[(t+s)%23]>1){
    for(int i=0;i<23;i++){
     int v=a[(t+i*s)%23];
     if(v>a[i])return;
     if(v<a[i])break;
    }
   }
  }
  out.insert(a);
  return;
 }
 for(int j=start;j<23;j++){
  if(start<2&&j!=start)break;
  for(int r:{3,5}){
   int v=(r*r-1)/8;
   if(v<=q){
    a[j]=r;patterns(out,a,q-v,j+1);a[j]=1;
   }
  }
 }
}
void emit(const Row& a,const Row& b,int q){
 for(int j=0;j<=11;j++)assert(corr(a,j)+corr(b,j)==(j?-10:222));
 #pragma omp critical
 {
 printf("pair %d ",q);
 for(int i:a)printf("%d",(i+5)/2);
 printf(" ");
 for(int i:b)printf("%d",(i+5)/2);
 puts("");
 }
}
long long search(Row x,int q){
 int total=(accumulate(x.begin(),x.end(),0)-1)/2;
 vector<int> mask[33];
 for(int i=0;i<4096;i++){
  int w=0;for(int j=0;j<12;j++)if((i>>j)&1)w+=x[j];
  mask[w].push_back(i);
 }
 long long tested=0;
 const auto& cache=table;
 for(int i=0;i<2048;i++){
  Row b=x;int w=0;for(int j=12;j<23;j++)if(i>>(j-12)&1)w+=b[j];else b[j]=-b[j];
  if(w>total)continue;
  for(int s:mask[total-w]){
   for(int j=0;j<12;j++)b[j]=((s>>j)&1)?x[j]:-x[j];
   tested++;
   U k=fast(b,q); if(tested<3)assert(k==key(b,q,false));if(!filterK[hashK(k)])continue;auto it=cache.find(k);
   if(it!=cache.end())emit(it->second,b,q);
  }
 }
 return tested;
}
int main(){
 setbuf(stdout,nullptr);
 auto start=omp_get_wtime();
 Row x{};table.reserve(9000000);gen(x,0,0,0);
 printf("table %zu time %.2f\n",table.size(),omp_get_wtime()-start);
 for(int q=7;q<=Q;q++){
  x.fill(1);set<Row> shapes;patterns(shapes,x,q,0);
  vector<Row> v(shapes.begin(),shapes.end());
  long long tested=0;
  #pragma omp parallel for num_threads(6) reduction(+:tested) schedule(dynamic)
  for(int i=0;i<(int)v.size();i++)tested+=search(v[i],q);
  printf("stage %d shapes %zu tested %lld seconds %.2f\n",q,v.size(),tested,omp_get_wtime()-start);
 }
}
