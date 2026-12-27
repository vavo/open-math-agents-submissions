#include <cstdlib>
#include <cstdio>
#include <numeric>
#include <vector>
using u=unsigned long long;
int main(int argc,char**argv){
 if(argc!=2)return 1;
 int N=atoi(argv[1]);
 if(N<10||N>32000000)return 1;
 std::vector<int> l(N);
 for(int i=3;i<N;i+=2)if(!l[i])for(int j=i;j<N;j+=2*i)if(!l[j])l[j]=i;
 for(int x=9;x<N;x+=2)if(l[x]!=x){
  u M=u(x)*l[x];
  for(int t=x;t>1;t/=l[t]){
   u q=l[t];
   for(u e=2*q;e<=M;e+=2*q)if(__builtin_popcountll(e&x)==1){M=e;break;}
  }
  for(int t=x;t>1;){
   int p=l[t];do t/=p;while(t%p==0);
   for(u y=p;y<M;y+=2*p)if((x&y)==1&&l[std::gcd(u(x),y)]==p)
    printf("%d %llu\n",x,y);
  }
 }
}
