#include <cstdio>
#include <cstdlib>
#include <vector>
using u=unsigned long long;
int main(int argc,char**argv){
 int N=atoi(argv[1]);std::vector<int> l(N);
 for(int i=3;i<N;i+=2)if(!l[i])for(int j=i;j<N;j+=2*i)if(!l[j])l[j]=i;
 for(u p=3;p<N;p+=2)if(l[p]==p){
  for(u k=2;k<p;k++){
   u y=p*k;
   if(k%2==0){if(__builtin_popcountll(p&y)==1)break;}
   else if((p&y)==1){
    u m=1;
    for(int t=k;t>1;t/=l[t]){
     u q=l[t];
     for(u e=2*q;e<p;e+=2*q)if(__builtin_popcountll(e&y)==1){m=0;break;}
     if(!m)break;
    }
    if(m)printf("%llu %llu %llu\n",p,k,y);
   }
  }
 }
}
