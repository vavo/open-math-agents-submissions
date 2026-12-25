#include <cstdio>
#include <cmath>
#include <cstdint>
using F=long double;
constexpr int N=260;
int lpf[N+1],x[N+1];
int64_t tries[N+1],pass[N+1];
F mom[N+1],pred[N+1][N+1];
int dumps;
void search(int n,int s,F e,int left,int right){
 int i=n-1;
 if(n>N){
  if(dumps++<24){
   for(int k=2;k<=N;k++)if(lpf[k]==k)printf("%c","-0+"[x[k]+1]);
   printf(" %.5Le\n",e);
  }
  return;
 }
 int a=lpf[n]==n?-1:x[lpf[n]]*x[n/lpf[n]],b=lpf[n]==n?1:a;
 if(n==2)b=-1;
 for(x[n]=a;x[n]<=b;x[n]++){
  int z=x[n];
  if(s+z<0)continue;
  int l=left+(n%6==1?z:0),r=right+(n%6==5?z:0);
  if(n>3&&x[3]==1&&(l<0||r>0))continue;
  tries[n]++;
  mom[i]=((F)x[n]/n-(i>1?(F)x[i-1]/(i-1):0))/2;
  F d=mom[i];
  for(int j=1;j<i;j++)d-=pred[i-1][j]*mom[i-j];
  if(fabsl(d)>=e)continue;
  F c=d/e;
  for(int j=1;j<i;j++)pred[i][j]=pred[i-1][j]-c*pred[i-1][i-j];
  pred[i][i]=c;
  pass[n]++;
  search(n+1,s+z,e*(1-c*c),l,r);
 }
}
int main(){
 for(int i=2;i<=N;i++)if(!lpf[i])for(int j=i;j<=N;j+=i)if(!lpf[j])lpf[j]=i;
 x[1]=1;mom[0]=1;
 search(2,1,1,1,0);
 for(int i=2;i<=N;i++)if(i%10==0||i<10)printf("%d %ld %ld\n",i,tries[i],pass[i]);
}
