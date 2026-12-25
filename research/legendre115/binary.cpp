#include <cstdio>
#include <algorithm>
#include <cstdint>
#include <cassert>
#include <cstring>
using namespace std;
int cost[32][32][3];
int sum(int *r,int k,int d){
 int v=0;
 for(int i=0;i<23;i++)v+=cost[r[i]][r[(i+k)%23]][d];
 return v;
}
int main(){
 for(int x=0;x<32;x++)for(int y=0;y<32;y++)for(int d=0;d<3;d++)
  cost[x][y][d]=__builtin_popcount(x&((y<<d)|(y>>(5-d))));
 char s[26];int a[23],b[23],idx[23];long long ss[25]={};
 int options[][2]={{0,0},{1,1},{12,18},{13,19},{30,30},{31,31}};
 while(scanf("%23s",s)==1){
  int n=0,t[12][3];
  for(int j=0;j<23;j++){
   assert(scanf("%d",a+j)==1);
   b[j]=options[s[j]-48][0];
   if(s[j]=='2'||s[j]=='3')idx[n++]=j;
  }
  for(int k=0;k<=11;k++)for(int d=0;d<3;d++)t[k][d]=56-sum(a,k,d);
  for(int m=0;m<(1<<n);m++){
   for(int j=0;j<n;j++)b[idx[j]]=options[s[idx[j]]-48][(m>>j)&1];
   ss[0]++;
   if(sum(b,0,1)!=t[0][1])continue;
   ss[1]++;
   int k=1;
   for(;k<12;k++){
    if(sum(b,k,0)!=t[k][0])break;
    ss[2*k]++;
    if(sum(b,k,1)!=t[k][1])break;
    ss[2*k+1]++;
   }
   if(k==12){
    puts("HIT");
    for(int *r:{a,b}){
     for(int i=0;i<115;i++)putchar('0'+((r[i%23]>>(i%5))&1));
     puts("");
    }
   }
  }
 }
 for(auto i:ss)printf("%lld ",i);
 puts("");
}
