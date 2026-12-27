#include <numeric>
#include <cstdio>
#include <cstdlib>
#include <vector>
using u=unsigned long long;
int main(int argc,char**argv){
 int N=atoi(argv[1]);std::vector<int> l(N);
 for(int i=3;i<N;i+=2)if(!l[i])for(int j=i;j<N;j+=2*i)if(!l[j])l[j]=i;
 auto bound=[&](int x,int p,int cap){
  for(int e=2*p;e<cap;e+=2*p)if(__builtin_popcount(e&x)==1)return e;
  return cap;
 };
 auto best=[&](int x, int cap){
  for(int t=x;t>1;t/=l[t])cap=bound(x,l[t],cap);
  return cap;
 };
 int n=0,m=0,h=0;
 for(int x=9;x<N;x+=2)if(l[x]!=x){
  int M=best(x,N);if(M<=x)continue;
  h++;
  for(int t=x;t>1;){
   int p=l[t];do t/=p;while(t%p==0);
   for(int y=x+2*p;y<M;y+=2*p)if((x&y)==1&&l[std::gcd(x,y)]==p){
    n++;printf("%d %d %d\n",x,y,l[y]);
    if(best(y,x)==x&&m++<15)printf("%d %d shared %d lpf %d %d\n",x,y,p,l[x],l[y]);
   }
  }
 }
 printf("%d composite high, %d ascents, %d survive\n",h,n,m);
}
