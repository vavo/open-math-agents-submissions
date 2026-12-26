#include <bits/stdc++.h>
using namespace std;
using W=uint64_t;
constexpr int N=7000, R=16, B=R*N/64*64+64;
static int p[R+1][N+1];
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
 static int inv[R+1][R][2*B+1];
 for(int i=1;i<=R;i++)for(int r=0;r<i;r++)for(int j=0;j<=N;j++)
  inv[i][r][B+p[i][j]-p[r][j]]=j+1;
 for(int n=5;n<=R;n++){
  int pred[N+1],col[N+1],depth[N+1],best=0,sw=0;
  map<int,int> seen;
  for(int m=1;m<=2500;m++){
   for(int k=1;k<=N && p[n][k]!=m;k++){
    pred[k]=depth[k]=0;
    if(p[n][k]<m)continue;
    int c=0,j=0,i=0;
    for(int r=1;r<n;r++){
     int t=inv[n][r][B+m-p[r][k]]-1;
     if(t>=0&&t<k){c++;j=t;i=r;}
    }
    if(c!=1||p[n][j]<=m)continue;
    pred[k]=j;col[k]=i;
    depth[k]=1;
    int l=pred[j];
    if(!l||col[j]==i)continue;
    int r=col[j],u=0,q=0,t=0;
    depth[k]+=depth[j];sw++;
    best=max(best,depth[k]);
    for(int a=1;a<i;a++){
     int b=inv[i][a][B+p[i][k]-p[a][j]]-1;
     if(b>=0&&b<j){u++;q=a;t=b;}
    }
    assert(u>0);
    if(u!=1)continue;
    int key=(r==q?100:0)+10*(1+(t>l)-(t<l))+(p[i][t]>p[i][k]);
    if(!seen[key]++&&n<=7)cout<<"type "<<key<<" n m l j k r i q t "<<n<<" "<<m<<" "<<l<<" "<<j<<" "<<k<<" "<<r<<" "<<i<<" "<<q<<" "<<t<<endl;
   }
  }
  cout<<"n "<<n<<" forcedSwitches "<<sw<<" maxEdges "<<best<<" types";
  for(auto [key,v]:seen)cout<<" "<<key<<":"<<v;
  cout<<endl;
 }
}
