#include <cstdio>
#include <cstdint>
#include <vector>
#include <numeric>
using namespace std;
using u=uint64_t;
using big=__uint128_t;
u mul(u a,u b,u m){return big(a)*b%m;}
u modpow(u a,u e,u m){
 u t=1;
 for(;e;e>>=1,a=mul(a,a,m))if(e&1)t=mul(t,a,m);
 return t;
}
struct X {u a,b;};
X W(u j,u r){
 X x{1,0};
 if(j)for(int i=63-__builtin_clzll(j);i>=0;i--){
   auto [a,b]=x;
   u y=(a*a+b*b)%r,z=(2*a*b+b*b)%r;
   x=(j>>i&1)?X{z,(y+z)%r}:X{y,z};
 }
 return x;
}
bool full(u r,u k){
 u a=k;
 for(u i=2;i<=a;i++)if(a%i==0){
  auto x=W(k/i,r);
  if(x.a==1&&x.b==0)return false;
  while(a%i==0)a/=i;
 }
 auto x=W(k,r);return x.a==1&&!x.b;
}
u inverse(u a,u m){
 u x=0,y=1,b=m;
 while(a){u t=b/a; b%=a;swap(b,a);x=(x+m-mul(t,y,m))%m;swap(x,y);}
 return x;
}
int main(){
 constexpr int N=300000;
 vector<bool> c(N);
 vector<u> ps,qs;
 for(u r=2;r<N;r++)if(!c[r]){
   for(u j=r*r;j<N;j+=r)c[j]=true;
   if(r<47||modpow(129,(r-1)/2,r)!=1)continue;
   if(r%3==1&&(r%5==2||r%5==3)&&r<3000&&full(r,2*(r+1)))ps.push_back(r);
   if(r%12==11&&(r%5==1||r%5==4)&&full(r,r-1))qs.push_back(r);
 }
 printf("p pool %zu q pool %zu\n",ps.size(),qs.size());
 for(int e=2;e<=4;e++){
  bool done=false;
  for(u p:ps){
   u P=1;for(int i=1;i<e;i++)P*=p;
   u A=P*(p+1);
   for(u q:qs){
    if(p>=q||gcd(A,(q-1)/2)!=1)continue;
    if(W((2*P*p-4)%(q-1),q).b!=q-5)continue;
    for(int f=2;f<=200000;f+=2){
     u R=modpow(q,f-1,2*A),B=mul(R,(q-1)/2,A);
     u J=(mul(2*p*P,mul(R,q,2*A),2*A)+2*A-4)%(2*A);
     if(W(J%(2*p+2),p).b!=p-5)continue;
     u t=mul((A/2+2*A-J)%A,inverse(B,A),A);
     if(t%3||t*(q-1)>2*P*(q-p-1))continue;
     printf("compatible p=%lu q=%lu e=%d f=%d A=%lu t=%lu Jmod2A=%lu\n",p,q,e,f,A,t,J);
     done=true;break;
    }
    if(done)break;
   }
   if(done)break;
  }
  if(!done)printf("no example e=%d\n",e);
 }
}
