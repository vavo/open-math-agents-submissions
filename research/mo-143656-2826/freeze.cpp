#include <algorithm>
#include <cmath>
#include <cstdio>
#include <random>
using namespace std;
mt19937 g(143656);
const int n=36;
int a[3][n],col[n];
int score(){
 int m[3][12]={},p=0;
 for(int i=0;i<n;i++){
  int bit=1<<col[i];
  for(int j=0;j<3;j++){
   int &r=m[j][a[j][i]];
   if(r&bit)p+=5;
   r|=bit;
  }
 }
 for(int i=0;i<n;i++)
  p+=6-__builtin_popcount(m[0][a[0][i]]|m[1][a[1][i]]|m[2][a[2][i]]);
 for(int x=0;x<n;x++)for(int y=x+1;y<12*(x/12+1);y++)if(a[0][x]==a[0][y]&&a[1][x]==a[1][y]&&a[2][x]==a[2][y])p+=8;
 return p;
}
int main(){
 int best=300;
 for(int k=0;k<70;k++){
  for(int i=0;i<n;i++){
   col[i]=i<24?3+i%3:i%3;
   a[0][i]=1+i/4;
   a[1][i]=i<12?i/3:4+(i-12)/4;
   a[2][i]=12<=i&&i<24?(i-12)/3:4+(i<12?i:i-12)/4;
  }
  int s=score();
  for(int t=0;t<400000;t++){
   int r=g()%3,x=g()%n,y=g()%n;
   if((r==1&&(x<12||y<12))||(r==2&&((x>=12&&x<24)||(y>=12&&y<24))))continue;
   if(a[r][x]==a[r][y])continue;
   swap(a[r][x],a[r][y]);
   int u=score();
   if(u>s&&g()/4294967296.0>exp((s-u)/(1.8-1.74*(t%50000)/50000.0)))swap(a[r][x],a[r][y]);
   else s=u;
   if(s<best){best=s;if(best<4)fprintf(stderr,"%d\n",best);}
   if(!s){
    for(int i=0;i<n;i++)printf("%d %d %d %d\n",a[0][i],a[1][i],a[2][i],col[i]);
    return 0;
   }
  }
 }
 return 1;
}
