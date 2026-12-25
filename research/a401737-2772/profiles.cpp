#include <algorithm>
#include <cstdint>
#include <cstdio>
using namespace std;
constexpr int M=131,P=245760;
unsigned char a[M][M+2*P+1935036];
constexpr int B=8*P;
int main(){
 for(int i=0;i<M;i++){
  auto row=a[i];
  for(int j=0;j<B+P+M;j++){
   unsigned bits=0;
   for(int d=1;d<=min(i,j);d++){
     auto b=a[i-d]+j;
     unsigned c=b[0];
     bits|=(unsigned(b[-d]==c&&row[j-d]==c)<<c);
   }
   row[j]=__builtin_ctz(~bits);
   if(row[j]>=31)return 3;
  }
  for(int j=0;j<=i;j++)if(j<i&&row[B+P+j]!=row[B+j])return 4;
 }
 for(int i=0;i<M;i++){
    for(int j=0;j<i;j++)if(a[i][j]!=a[j][i])return 5;
    int c=a[i][i],b=a[i][B+i],m=-1,reg=0;
    for(int j=B;j<B+P;j++){
       m=max(m,int(a[i][j]));
       if(a[i][j]==c)reg++;
    }
    int good=0,hit=0;
    for(int j=0;j<i;j++){
      if(a[i][B+j]==a[j][B+i])good++;
      if(a[j][B+i]==a[j][j])hit|=1<<a[j][j];
    }
    printf("%d d%d b%d H%d eq%d mov%d mask=%x ret=%d\n",i,c,b,m,good,i-good,hit,reg);
 }
}
