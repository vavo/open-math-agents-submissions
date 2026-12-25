#include <algorithm>
#include <cstdio>
#include <cstdlib>
using namespace std;
int c[65536],v[8];
void rec(int n){
 if(n==8)return;
 for(int i=0;i<n;i++)for(int j=0;j<i;j++)for(int f=0;f<5;f++){
  int a=v[i],b=v[j];
  int y=f==4?a^b:((f&1)?65535^a:a)&((f&2)?65535^b:b);
  c[y]=c[y^65535]=min(c[y],n-3);
  v[n]=y;rec(n+1);
 }
}
bool valid(int code){
 int m=0;
 for(int j=0;j<3;j++,code>>=4){
  int x=code&15;
  if(!x||(m&x))return false;
  m|=x;
 }
 return true;
}
int main(){
 fill(c,c+65536,5);
 for(int i=0;i<4;i++){
  for(int x=0;x<16;x++)if(x>>i&1)v[i]|=1<<x;
  c[v[i]]=c[v[i]^65535]=0;
 }
 c[0]=c[65535]=0;rec(4);
 for(int n=7;n<=8;n++)for(int r=0;r<3;r++){
  int best=100,minjoin[3]={5,5,5};
  for(int a=0;a<4096;a++)if(valid(a))for(int b=0;b<4096;b++)if(valid(b)){
   int d=(a!=(n==7?0x528:0x285))+(b!=0x285);
   int mask=0,goal=0;
   for(int i=0;i<3;i++)for(int j=0;j<3;j++){
    for(int x=0;x<4;x++)if(a>>(4*(2-i)+x)&1)
     for(int y=0;y<4;y++)if(b>>(4*(2-j)+y)&1){
      mask|=1<<(4*x+y);
      if((i+j)%3==r)goal|=1<<(4*x+y);
     }
   }
   int z=65535^mask;
   for(int h=z;;h=(h-1)&z){
    minjoin[d]=min(minjoin[d],c[goal|h]);
    if(!h)break;
   }
  }
  for(int d=0;d<3;d++)best=min(best,3*n-10+d+minjoin[d]);
  printf("n=%d r=%d terminal %d,%d,%d total lower %d expected %d\n",n,r,minjoin[0],minjoin[1],minjoin[2],best,3*n-5-((n+r)%3==0));
 }
}
