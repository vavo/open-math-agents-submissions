#include <bits/stdc++.h>
using namespace std;
using W=uint64_t;
constexpr int N=120000, R=9, B=R*N/64*64+64;
static int p[R+1][N+1], D[R+1][R+1];
static W mask[R][3*B/64+3];
int main(){
 for(int i=1;i<=R;i++){
  memset(mask,0,sizeof mask);
  for(int r=0;r<i;r++)mask[r][B/64]=1;
  int lo=1, off[R],sh[R];
  for(int k=1;k<=N;k++){
   for(int r=0;r<i;r++){
    int a=B+lo-p[r][k];
    off[r]=a/64;sh[r]=a%64;
   }
   int v=lo;
   for(int t=0;;t++){
    W w=0;
    for(int r=0;r<i;r++){
     W *u=&mask[r][off[r]+t];
     w|=(u[0]>>sh[r])|((u[1]<<(63-sh[r]))<<1);
    }
    if(~w){v+=__builtin_ctzll(~w);break;}
    v+=64;
   }
   p[i][k]=v;
   for(int r=0;r<i;r++){
    int a=B+v-p[r][k];
    mask[r][a/64]|=W(1)<<(a%64);
   }
   while((mask[0][(B+lo)/64]>>(lo%64))&1)lo++;
  }
  cout<<"row "<<i<<" mex "<<lo<<" end "<<p[i][N]<<endl;
 }
 for(int i=3;i<=R;i++){
  int bins[2][80]={},rec[2]={},clear[2]={},M[R]={},maxi=0;
  double mx[2]={},mn[2]={100.,100.};
  for(int k=1;k<=N;k++){
   bool h=p[2][k]>k,z=true;
   for(int r=2;r<i;r++){
    z&=p[r][k]>M[r];
    M[r]=max(M[r],p[r][k]-p[i][k]);
   }
   if(k>N/2){
    double slope=p[i][k]/double(k);
    bins[h][int(slope*8)]++;
    mx[h]=max(mx[h],slope);mn[h]=min(mn[h],slope);
    rec[h]+=p[i][k]>maxi;clear[h]+=z;
   }
   maxi=max(maxi,p[i][k]);
  }
  for(int h=0;h<2;h++){
   cout<<i<<" high "<<h<<" min,max "<<mn[h]<<" "<<mx[h]<<" records "<<rec[h]<<" clear "<<clear[h]<<" bins";
   for(int b=0;b<=mx[h]*8;b++)cout<<" "<<bins[h][b];
   cout<<endl;
  }
 }
}
