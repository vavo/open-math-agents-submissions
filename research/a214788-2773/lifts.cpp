#include <cstdint>
#include <cstdio>
#include <vector>
using u=uint64_t;
using big=__uint128_t;
thread_local u M;
struct R { u a,b; };
u mul(u a,u b){return big(a)*b%M;}
u plus(u a,u b){return a+b>=M?a+b-M:a+b;}
R operator+(R x,R y){return {plus(x.a,y.a),plus(x.b,y.b)};}
R operator-(R x,R y){return {plus(x.a,M-y.a),plus(x.b,M-y.b)};}
R operator*(R x,R y){
 return {plus(mul(x.a,y.a),mul(129,mul(x.b,y.b))),plus(mul(x.a,y.b),mul(x.b,y.a))};
}
u power(u a,u k){
 u b=1;
 for(;k;k>>=1,a=mul(a,a))if(k&1)b=mul(a,b);
 return b;
}
int test(u r,bool p){
 M=r;
 if(power(129,(r-1)/2)!=1)return 0;
 M=r*r;
 R s{(M-75)/2,(M+7)/2},x{0,0},y{1,0};
 unsigned k=p?r+1:r-1;
 for(int i=31-__builtin_clz(k);i>=0;i--){
  R a=x*(y+y-s*x),b=y*y-x*x;
  if((k>>i)&1)x=b,y=s*b-a;
  else x=a,y=b;
 }
 if(x.a%r||x.b%r)return -1;
 M=r;
 if(mul(x.a/r,x.a/r)==mul(129,mul(x.b/r,x.b/r)))return 2;
 return 1;
}
int main(){
 const int N=1000000000;
 std::vector<bool> composite(N/2);
 for(int i=3;i*i<N;i+=2)if(!composite[i/2])
  for(int j=i*i;j<N;j+=2*i)composite[j/2]=true;
 int pc=0,qc=0,ph=0,qh=0,err=0;
 #pragma omp parallel for num_threads(6) reduction(+:pc,qc,ph,qh,err) schedule(dynamic,65536)
 for(int r=29;r<N;r+=2){
  if(composite[r/2]||r==43)continue;
  bool p=r%3==1&&(r%5==2||r%5==3);
  bool q=r%12==11&&(r%5==1||r%5==4);
  if(!p&&!q)continue;
  int h=test(r,p);
  if(h<0)err++;
  if(h>0)(p?pc:qc)++;
  if(h==2){
   (p?ph:qh)++;
   printf("lift %c %d\n",p?'p':'q',r);fflush(stdout);
  }
 }
 printf("below %d tested p %d q %d lifts p %d q %d errors %d\n",N,pc,qc,ph,qh,err);
 return err!=0;
}
