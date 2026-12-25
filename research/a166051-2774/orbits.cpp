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
int main(){
 const int M=250000;
 vector<int> phi(M),sq(M);
 iota(phi.begin(),phi.end(),0);
 for(int i=2;i<M;i++)if(phi[i]==i){
  for(int j=i;j<M;j+=i)phi[j]-=phi[j]/i;
  if(i<M/i)for(int j=i*i;j<M;j+=i*i)sq[j]=1;
 }
 for(int kind:{3,1}){
 int count=0,tests=0,maxhit=0,found=0;
 for(int m=kind==3?79:181;m<M;m+=24){
  if(sq[m])continue;
  int size=phi[m],k=m*kind;
  vector<int> c(m,-1),a(m);
  int h=0;
  for(int i=1;i<m;i++)if(c[i]==-1&&gcd(i,m)==1){
   vector<int> q{i};c[i]=h;
   for(int j=0;j<(int)q.size();j++){
    int x=q[j];a[x]=js(x,m);
    for(int y:{m-x,(2*x)%m,(3*x)%m})if(c[y]==-1)c[y]=h,q.push_back(y);
   }
   if(++h==1&&(size==(int)q.size()||size>16*(int)q.size()))break;
  }
  if(h<=1)continue;
  count++;
  for(int mask=0;mask<(1<<h);mask+=2){
    ++tests;
    int s=0,i;
    for(i=1;i<=k/2;i++){
     int j=i%m;
     if(!a[j])continue;
     int d=(mask>>c[j]&1)?-a[j]:a[j];
     s+=kind==3?d*((i%3==1)-(i%3==2)):d;
     if(s<0)break;
    }
    if(i>maxhit)maxhit=i;
    if(s>=0){
     printf("pass k=%d m=%d prime=%d h=%d mask=%d\n",k,m,phi[m]==m-1,h,mask);
     fflush(stdout);++found;
     if(!mask)return 2;
    }
  }
 }
 printf("kind=%d moduli=%d tests=%d max=%d found=%d\n",kind,count,tests,maxhit,found);
 fflush(stdout);
 }
}
