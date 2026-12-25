#include <cstdio>
#include <cstdlib>
#include <cstdint>
using T=unsigned;
T v[12], a[12], b[12], op[12],goal, leftm, rightm,sep[65536];
unsigned long long tried[10],checks;
inline T apply(T x,T y,int i){
 if(i==4)return x^y;
 return ((i&1)?x^65535:x)&((i&2)?y^65535:y);
}
T masks[3],all;
int costs[4096];
void paircost(T x,T y,int cost,int i,int j,int t,int h){
 int code=0;
 for(int r=0;r<3;r++){
  int d=0;T a=masks[r]&x,b=masks[r]&~x;
  if(a&y)d|=1;
  if(a&~y)d|=2;
  if(b&y)d|=4;
  if(b&~y)d|=8;
  if(((code&15)|(code>>4))&d)return;
  code=16*code+d;
 }
 if(costs[code]&&costs[code]<=cost)return;
 costs[code]=cost;
 printf("%x %d %x %x %d",code,cost,x,y,h);
 for(int z=4;z<cost+3;z++)printf(" %d,%d,%d",a[z],b[z],op[z]);
 printf(" %d,%d,%d\n",i,j,t);
}
void rec(int n,int jmin,int imin,int omin,int loose,int hits){
 tried[n-4]++;
 if(n==10){
  for(int h=0;h<n;h++)if(sep[v[h]]){
   for(int j=jmin;j<n;j++)for(int i=(j==jmin?imin:0);i<j;i++){
    if(loose&~((1<<i)|(1<<j)|(1<<h)))continue;
    for(int t=(j==jmin&&i==imin?omin:0);t<5;t++){
     T y=apply(v[i],v[j],t);
     if(sep[y])paircost(v[h],y,7,i,j,t,h);
    }
   }
  }
  return;
 }
 for(int j=jmin;j<n;j++){
  if(n==4&&j!=1)continue;
  for(int i=(j==jmin?imin:0);i<j;i++){
   int l=(loose&~((1<<i)|(1<<j)))|(1<<n);
   if(__builtin_popcount(l)>12-n)continue;
   for(int t=(j==jmin&&i==imin?omin:0);t<5;t++){
    T u=apply(v[i],v[j],t);
    if(n==9&&!hits&&!sep[u])continue;
    if(u==0||u==65535)continue;
    int x=0;
    while(x<n&&u!=v[x]&&u!=(65535^v[x]))x++;
    if(x<n)continue;
    if(sep[u]&&hits)for(int h=0;h<n;h++)if(sep[v[h]]&&!(l&~((1<<h)|(1<<n))))paircost(v[h],u,n-3,i,j,t,h);
    a[n]=i;b[n]=j;op[n]=t;v[n]=u;
    rec(n+1,j,i,t+1,l,hits+sep[u]);
   }
  }
 }
}
int main(){
 for(int s=0;s<16;s++){
  for(int j=0;j<4;j++)if((s>>j)&1)v[j]|=1<<s;
  int r=__builtin_popcount(s)%3;
  masks[r]|=1<<s;
 }
 for(T z=0;z<65536;z++)for(T x:masks)for(T y:masks)if((z&x)==0&&(z&y)==y)sep[z]=1;
 rec(4,1,0,0,0,0);
}
