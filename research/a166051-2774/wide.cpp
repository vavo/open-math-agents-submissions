#include <algorithm>
#include <cstdio>
#include <vector>
#include <numeric>
using namespace std;
int js(int a,int n){
 int s=1;
 while(a){
  int z=__builtin_ctz(a);a>>=z;
  if((z&1)&&(n%8==3||n%8==5))s=-s;
  if(a%4==3&&n%4==3)s=-s;
  swap(a,n);a%=n;
 }
 return n==1?s:0;
}
#include <random>
int main(){
 vector<int> mods{6559,119191,245791,228727,166231,218023,169663,166327,249631,244615,172207};
 int wins=0;
 #pragma omp parallel for num_threads(5) schedule(dynamic,1) reduction(+:wins)
 for(int mi=0;mi<(int)mods.size();mi++){
 int m=mods[mi],k=3*m;
 vector<int> c(m,-1),a(m);
 int h=0;
 for(int i=1;i<m;i++)if(c[i]==-1&&gcd(i,m)==1){
   vector<int> q{i};c[i]=h;
   for(int j=0;j<(int)q.size();j++){
    int x=q[j];a[x]=js(x,m);
    for(int y:{m-x,(2*x)%m,(3*x)%m})if(c[y]==-1)c[y]=h,q.push_back(y);
   }h++;
 }
 vector<pair<int,int>> terms;
 for(int i=1;i<=k/2;i++)if(i%3&&a[i%m])terms.emplace_back(c[i%m],(i%3==1?1:-1)*a[i%m]);
 mt19937_64 gen(m);
 int tries=h==24?(1<<23):12000000;
 int best=0;
 for(int test=0;test<tries;test++){
  uint64_t masks[2]={h==24?2ULL*test:(gen()&~1ULL),gen()};
  int s=0,i=0;
  for(auto [j,d]:terms){
   s+=((masks[j>>6]>>(j&63))&1)?-d:d;
   if(s<0)break;
   i++;
  }
  best=max(i,best);
  if(!s){
   printf("pass %d %d %llu %llu test %d\n",m,h,(unsigned long long)masks[0],(unsigned long long)masks[1],test);
   fflush(stdout);wins++;break;
  }
 }
 printf("m %d h %d best %d of %zu\n",m,h,best,terms.size());fflush(stdout);
 }
 printf("found %d\n",wins);
}
