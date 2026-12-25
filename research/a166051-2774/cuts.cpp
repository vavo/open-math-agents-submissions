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
#include <cmath>
using row=vector<int>;
int solve(int m){
 vector<int> c(m,-1),a(m);
 int h=0;
 for(int i=1;i<m;i++)if(c[i]==-1&&gcd(i,m)==1){
   vector<int> q{i};c[i]=h;
   for(int j=0;j<(int)q.size();j++){
    int x=q[j];a[x]=js(x,m);
    for(int y:{m-x,(2*x)%m,(3*x)%m})if(c[y]==-1)c[y]=h,q.push_back(y);
   }h++;
 }
 vector<pair<int,int>> v;
 for(int i=1;i<=3*m/2;i++)if(i%3&&a[i%m])v.emplace_back(c[i%m],(i%3==1?1:-1)*a[i%m]);
 mt19937 g(m);
 row z(h),r(h),u(h);
 vector<row> cuts;
 vector<double> w;
 auto validate=[&](){
  int low=0;
  double worst=0;
  fill(r.begin(),r.end(),0);
  int sum=0,sq=0;
  for(auto [i,d]:v){
   sum+=z[i]*d;sq+=2*r[i]*d+1;r[i]+=d;
   if(sum<0&&sum*double(sum)>worst*sq){
    worst=sum*double(sum)/sq;u=r;low=sq;
   }
  }
  if(worst>0){
   cuts.push_back(u);w.push_back(1./low);
   return false;
  }
  printf("PASS m=%d h=%d cuts=%zu ",m,h,cuts.size());
  for(int i:z)putchar(i>0?'+':'-');
  putchar('\n');fflush(stdout);return true;
 };
 for(int t=0;t<350;t++){
  z[0]=1;for(int i=1;i<h;i++)z[i]=1-2*(int)(g()%2);
  vector<int> tabu(h);
  for(int step=0;step<300;step++){
   vector<double> cost(h);
   bool valid=true;
   for(int j=0;j<cuts.size();j++){
    auto& x=cuts[j];
    int s=inner_product(x.begin(),x.end(),z.begin(),0);
    if(s<0)valid=false;
    if(s>=12&&s>2*sqrt(1/w[j]))continue;
    for(int i=1;i<h;i++){
     int y=min(0,s-2*z[i]*x[i]),b=min(0,s);
     cost[i]+=w[j]*(y*double(y)-b*double(b));
    }
   }
   if(valid){if(validate())return 1;continue;}
   int p=-1;double best=1e20;
   for(int i=1;i<h;i++)if(tabu[i]<=step&&cost[i]<best)best=cost[i],p=i;
   if(p<0)break;
   z[p]*=-1;tabu[p]=step+2+g()%6;
  }
 }
 printf("m=%d cuts=%zu unresolved\n",m,cuts.size());fflush(stdout);return 0;
}
int main(){
 vector<int> ms{119191,245791,228727,166231,218023,169663,166327,249631,244615,172207};
 for(int m:ms)if(solve(m))break;
}
