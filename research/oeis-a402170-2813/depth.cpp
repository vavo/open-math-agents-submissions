#include <bits/stdc++.h>
using namespace std;
using W=uint64_t;
constexpr int N=50000, R=20, B=R*N/64*64+64;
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
 constexpr int shifts=32,L=5;
 vector<int> M(R+1), inv(R*(B+1));
 vector<int> depth(N+1), ends(N+1);
 for(int n=3;n<=R;n++){
  for(int i=2;i<n;i++)for(int j=1;j<=N;j++){
   int d=p[i][j]-p[n][j];
   if(d>=1)inv[i*(B+1)+d]=j;
  }
  int worst[L+1]={},worstpath[L+1]={},worstdepth=0,records=0;
  for(int w=1;w<=shifts;w++){
   int paths[L+1]={},vertices[L+1]={};
   for(int k=1;k<=N;k++){
    depth[k]=ends[k]=0;
    int c=0;
    for(int i=2;i<n;i++){
     int d=p[i][k]-w;
     if(d<1)continue;
     int j=inv[i*(B+1)+d];
     if(!j||j>=k)continue;
     depth[k]=max(depth[k],depth[j]+1);
     ends[k]++;
     c+=ends[j];
    }
    paths[1]+=ends[k];paths[2]+=c;
    for(int h=1;h<=L;h++)vertices[h]+=depth[k]>=h;
    worstdepth=max(worstdepth,depth[k]);
   }
   records=max(records,*max_element(ends.begin(),ends.end()));
   for(int h=1;h<=L;h++){
    worst[h]=max(worst[h],vertices[h]);
    worstpath[h]=max(worstpath[h],paths[h]);
   }
  }
  cout<<"n="<<n<<" path1,2 "<<worstpath[1]<<" "<<worstpath[2]<<" depth "<<worstdepth<<" maxIndeg "<<records<<" reached";
  for(int h=1;h<=L;h++)cout<<" "<<worst[h];
  cout<<endl;
 }
}
