#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <vector>
using namespace std;
using U=unsigned long long;
constexpr int Q=131072;
const auto start=chrono::steady_clock::now();
struct Row {
 int lo=0;
 vector<U> data;
};
int main(){
 vector<int> pivot(3*Q,-1), col(3*Q,-1);
 for(int m=0;m<3*Q;m+=3)pivot[m]=col[m]=m;
 vector<Row> base[3];
 for(int s=1;s<=2;s++)base[s].resize(Q);
 int missing[3]={0,0,0};
 vector<U> a(Q/64+1);
 for(int q=4, prev=0;q<=Q;prev=q,q*=2){
  int N=3*q-3;
  for(int s=1;s<=2;s++)for(int i=max(0,prev-2);3*i+2*s<=N;i++){
   const int m=3*i+2*s;
   if(prev && m<=3*prev-3)continue;
   int lo=((i+1)/2)/64, hi=i/64;
   fill(a.begin()+lo,a.begin()+hi+1,0);
   for(int j=(i+1)/2;j<=i;j++)if(!((2*j-i)&(3*(i-j)+s)))a[j/64]|=1ULL<<(j%64);
   for(;;){
    while(hi>=lo && !a[hi])--hi;
    if(hi<lo)break;
    int j=hi*64+63-__builtin_clzll(a[hi]),n=3*j+s;
    auto& p=base[s][j];
    if(p.data.empty()){
     while(!a[lo])lo++;
     p.lo=lo;p.data.assign(a.begin()+lo,a.begin()+hi+1);
     col[n]=m;pivot[m]=n;
     if(j==missing[s]){
      while(missing[s]<Q && !base[s][missing[s]].data.empty())missing[s]++;
      printf("class %d first missing index %d after row %d\n",s,missing[s],m);
     }
     break;
    }
    if(p.lo<lo){fill(a.begin()+p.lo,a.begin()+lo,0);lo=p.lo;}
    for(int k=p.lo;k<=hi;k++)a[k]^=p.data[k-p.lo];
   }
  }
  int bad=0,holes=0;
  for(int m=0;m<=N;m++){
   int n=pivot[m];
   if(n<0)holes++;
   else if(col[N-m]!=N-n){
    if(bad++<3)printf("asymmetry m=%d n=%d expected=(%d,%d) actual row=%d\n",m,n,N-n,N-m,col[N-m]);
   }
  }
  printf("q=%d missing=%d asymmetric=%d elapsed=%.3f\n",q,holes,bad,chrono::duration<double>(chrono::steady_clock::now()-start).count());
  fflush(stdout);
  if(bad)return 2;
 }
}
