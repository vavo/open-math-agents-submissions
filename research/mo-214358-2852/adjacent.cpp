#include <algorithm>
#include <cstdio>
#include <vector>
#include <array>
using namespace std;

int main() {
 array<int,7> best{};
 for (int end=10000;end<=140000;end+=10000) {
  #pragma omp parallel for schedule(dynamic,8) num_threads(8)
  for(int n=end-9999;n<end;n+=2){
   if(n<5)continue;
   vector<int> pool, start(n), period(n);
   pool.reserve(n*7);
   array<int,7> score{}, pos{};
   for(int x=n-1;x>=1;--x){
    start[x]=pool.size();
    int t=x+1;
    while(t<n){
     pool.push_back(t);
     t=pool[start[t]+x%period[t]];
    }
    pool.push_back(n);
    int m=period[x]=int(pool.size())-start[x];
    for(int k=2;k<=6 && x+k<=n;++k){
     m=min(m,period[x+k-1]);
     if(m>score[k]){score[k]=m;pos[k]=x;}
    }
   }
   #pragma omp critical
   for(int k=2;k<=6;++k)if(score[k]>best[k]){
    best[k]=score[k];
    printf("k=%d min=%d n=%d x=%d periods",k,best[k],n,pos[k]);
    for(int j=0;j<k;j++)printf(" %d",period[pos[k]+j]);
    puts("");fflush(stdout);
   }
  }
  printf("done %d\n",end);fflush(stdout);
  if(best[2]>32)break;
 }
}
