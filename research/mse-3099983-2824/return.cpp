#include <cstdio>
#include <array>
#include <cassert>
#include <vector>
#include <algorithm>
#include <omp.h>
using namespace std;
using Z=long long;
struct Point {int x,y;};
// For degree two, u=X^2+aX+b, v=cX+d. Degree one stores X+b and d.
struct D {int n=0,a=0,b=0,c=0,d=0;};
struct Curve {
 int p,f[6]={},inv[3000]={};
 Point q[4];
 int mod(Z x) const {int r=x%p;return r<0?r+p:r;}
 void init(const int *z){
  p=*z++;
  inv[1]=1;
  for(int i=2;i<p;i++) inv[i]=p-(p/i)*inv[p%i]%p;
  f[0]=1;
  for(int i=0;i<5;i++){
   for(int j=i+1;j>=0;j--) f[j]=mod(f[j]*z[i]+(j?f[j-1]:0));
  }
  for(int i=0;i<4;i++)q[i]={z[5+2*i],z[6+2*i]};
 }
 D plus(D u,Point P) const {
  int x=P.x,y=P.y;
  if(!u.n)return {1,0,mod(-x),0,y};
  int den=mod(u.n==1?x+u.b:x*(x+u.a)+u.b);
  int h;
  if(den) h=mod((y-u.c*x-u.d)*(Z)inv[den]);
  else{
   if(mod(y+u.c*x+u.d)==0){
    if(u.n==1)return {};
    return {1,0,mod(u.a+x),0,mod(u.d-u.c*(u.a+x))};
   }
   // h=((F-v^2)/u)(x)/(2y)
   int t=0;
   if(u.n==1){
    for(int i=5;i>0;i--)t=mod(t*x+i*f[i]);
   }else{
    int a=mod(f[4]-u.a),b=mod(f[3]-u.b-u.a*a);
    int c=mod(f[2]-u.c*u.c-u.b*a-u.a*b);
    t=mod(mod(mod(x+a)*x+b)*x+c);
   }
   assert(y);
   h=mod(t*inv[mod(2*y)]);
  }
  if(u.n==1)return {2,mod(u.b-x),mod(-x*u.b),h,mod(u.d+h*u.b)};
  int l=mod(u.c+h*u.a),r=mod(u.d+h*u.b);
  int a=mod(f[4]-h*h-u.a+x);
  int b=mod(f[3]-2*h*l-u.b+x*u.a-(u.a-x)*a);
  return {2,a,b,mod(h*a-l),mod(h*b-r)};
 }
 D step(D a,int k,int sign) const {
  Point t=q[k];if(sign<0)t.y=p-t.y;
  return plus(a,t);
 }
};
using V=array<int,4>;
struct Search {
 Curve cr[6];
 long long tested=0,hits[6]={};
 int index,bound;
 vector<V> found;
 void visit(D u,V &v){
  tested++;
  if(u.n==2)return;
  hits[0]++;
  for(int j=1;j<6;j++){
   D w;
   for(int i=0;i<4;i++)
    for(int k=0;k<abs(v[i]);k++)w=cr[j].step(w,i,v[i]);
   if(w.n==2)return;
   hits[j]++;
  }
  found.push_back(v);
 }
 void loop(D u,int j,V &v,bool used){
  if(j==4){if(used) visit(u,v);return;}
  v[j]=0;
  loop(u,j+1,v,used);
  for(int s=1;s>=(used?-1:1);s-=2){
   D w=u;
   for(int a=1;a<=bound;a++){
    w=cr[0].step(w,j,s);v[j]=s*a;
    loop(w,j+1,v,true);
   }
  }
 }
};
#include "data.h"
int main(){
 const int n=sizeof(inputs)/sizeof(inputs[0]);
 int count=0;
 long long tot=0;
 #pragma omp parallel for num_threads(6) schedule(dynamic,1)
 for(int i=0;i<n;i++){
  Search s;
  s.bound=21;
  for(int j=0;j<6;j++)s.cr[j].init(inputs[i][j]);
  V v{};
  s.loop({},0,v,false);
  assert(s.tested==(43LL*43*43*43-1)/2);
  assert(s.found.size()>=4);
  #pragma omp critical
  {
   printf("G %d %lld",i,s.tested);
   for(auto a:s.hits)printf(" %lld",a);
   printf("\n");
   for(auto a:s.found)printf("P %d %d %d %d %d\n",i,a[0],a[1],a[2],a[3]);
   tot+=s.tested;count++;
   fflush(stdout);
  }
 }
 printf("END %d %lld\n",count,tot);
}
