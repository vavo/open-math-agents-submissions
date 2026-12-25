#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
using namespace std;
const char* base[][3]={
#include "rows.txt"
};
const int H=2187,N=H*H;
unsigned char dista[N];
int add[H][H],inv[N];
int sum(int x,int y){return add[x/H][y/H]*H+add[x%H][y%H];}
int minus3(int a,int b){return sum(a,inv[b]);}
void prep(){
 for(int x=0;x<H;x++)for(int y=0;y<H;y++)
  add[x][y]=((x+y)%3)+3*add[x/3][y/3];
 for(int x=0;x<N;x++)inv[x]=sum(x,x);
}
void init(int id){
 int cols[17]={};
 for(int j=0;j<17;j++){
  int c=0;
  if(j<3)for(int k=16;k>=3;k--)c=3*c+(base[id][2-j][k]-48);
  else c=j==3?1:3*cols[j-1];
  cols[j]=c;
 }
 for(int x=0;x<N;x++)dista[x]=x==0?0:dista[x/3]+(x%3!=0);
 for(int j=0;j<3;j++)for(int x=0;x<N;x++){
  int b=sum(x,cols[j]),c=minus3(x,cols[j]);
  dista[x]=min((int)dista[x],1+(int)min(dista[b],dista[c]));
 }
}
#ifndef LIB
int main(){
 prep();
 for(int i=0;i<4;i++){
  init(i);
  int h[15]={};vector<int> v;
  for(int x=0;x<N;x++){
   h[dista[x]]++;
   if(x<inv[x]&&dista[x]>=10)v.push_back(x);
  }
  printf("%d:",i);for(int n:h)printf(" %d",n);
  printf(" extensions %lu",v.size());fflush(stdout);
  long long pairs=0;
  for(int x:v)for(int y:v)if(x<y&&dista[sum(x,y)]>=9&&dista[minus3(x,y)]>=9)pairs++;
  printf(" pairs %lld\n",pairs);fflush(stdout);
 }
}
#endif
