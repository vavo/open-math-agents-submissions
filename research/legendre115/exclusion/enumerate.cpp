#include <cstdio>
#include <array>
#include <vector>
#include <set>
#include <cmath>
#include <algorithm>
#ifdef _OPENMP
#include <omp.h>
#else
#include <ctime>
double omp_get_wtime(){return double(clock())/CLOCKS_PER_SEC;}
int omp_get_thread_num(){return 0;}
#endif
using namespace std;
using V=array<int,12>;
struct seed{V c;int q;};
vector<seed> eligible;
using I=long long;
using W=__int128;
I F[3][12],G[12][12];
int common[32][32][3];
void init(int n,int k,I* out){
 I v[23]={};
 for(int i=1;i<n;i++){
  v[i]=llround(500000*cos(2*M_PI*i*k/n));
  v[0]-=v[i];
 }
 for(int j=0;j<=n/2;j++)for(int i=0;i<n;i++)
  out[j]+=v[i]*v[(i+j)%n]*(j?2:1);
}
bool good[1200][1200];
void generate(V &a,int pos,int n,int q){
 if(q>22||n>57||n+10*(12-pos)<57)return;
 if(pos<12){
  for(int j=0;j<=5;j++){
   a[pos]=j;
   generate(a,pos+1,n+2*j,q+2*((2*j-5)*(2*j-5)-1)/8);
  }
  return;
 }
 if(n!=57)return;
 for(int k=2;k<=11;k++)for(int j=1;j<=11;j++){
  int x=k*j%23,u=a[min(x,23-x)];
  if(u<a[j])return;
  if(u>a[j])break;
 }
 int ac[12]={};
 for(int j=0;j<12;j++)for(int i=0;i<23;i++){
  int k=(i+j)%23;
  ac[j]+=a[min(i,23-i)]*a[min(k,23-k)];
 }
 for(int h=1;h<=11;h++){
  I t=0;for(int j=0;j<12;j++)t+=ac[j]*G[h][j];
  if(t>58*G[h][0])return;
 }
 eligible.push_back({a,q});
}
struct stats {long long rows=0,proj=0,psd=0;};
int ids[6][2]={{0,0},{1,1},{12,18},{13,19},{30,30},{31,31}};
bool check(V r,int mode){
 int s[23],c[12][3]={};
 int sw[]={0,1,2,3,4,5,6,7,8,9,10,11,18,19,14,15,16,17,12,13,20,21};
 for(int i=0;i<=11;i++)s[i]=r[i];
 for(int i=1;i<=11;i++)s[23-i]=(mode==2&&r[i]>=12&&r[i]<=19)?sw[r[i]]:r[i];
 for(int j=0;j<12;j++)for(int i=0;i<23;i++){
  int *p=common[s[i]][s[(i+j)%23]];
  for(int k=0;k<3;k++)c[j][k]+=p[k];
 }
 for(int d=1;d<=2;d++){
  I v[12]={};
  for(int j=0;j<12;j++)for(int k=0;k<3;k++)v[j]+=c[j][k]*F[d][k];
  for(int h=1;h<=11;h++){
   W w=0;
   for(int j=0;j<12;j++)w+=W(v[j])*G[h][j];
   if(w>W(58)*F[d][0]*G[h][0])return false;
  }
 }
 return true;
}
void work(seed v,int mode,stats& t){
 V c=v.c;
 if(mode==2&&c[0]==3)return;
 int k=0;V r,ind;
 for(int j=0;j<12;j++){
  r[j]=ids[c[j]][0];if(c[j]==2||c[j]==3)ind[k++]=j;
 }
 for(int m=0;m<(1<<max(0,k-1));m++){
  t.rows++;
  for(int j=0;j<k;j++)r[ind[j]]=ids[c[ind[j]]][(m>>j)&1];
  int f[5]={};
  for(int j=0;j<=11;j++)for(int i=0;i<5;i++){
   f[i]+=r[j]>>i&1;
   if(j)f[i]+=(r[j]>>(mode==2?(i*2)%5:i))&1;
  }
  int a=0,b=0;for(int i=0;i<5;i++){a+=f[i]*f[i];b+=f[i]*f[(i+1)%5];}
  if(a>695||b>695||!good[a][b])continue;
  t.proj++;
  if(!check(r,mode))continue;
  t.psd++;
  #pragma omp critical
  {
   printf("row %d %d ",mode,v.q);
   for(int j:c)printf("%d",j);
   printf(" %d\n",m);
  }
 }
}
int main(){
 setbuf(stdout,nullptr);double begin=omp_get_wtime();
 for(int a=-7;a<=7;a++)for(int b=-7;b<=7;b++)for(int c=-7;c<=7;c++)for(int d=-7;d<=7;d++){
  int e=2-a-b-c-d;
  if(a*a+b*b+c*c+d*d+e*e>46)continue;
  int v[]={11+a,11+b,11+c,11+d,11+e};
  int u=0,w=0;
  for(int i=0;i<5;i++){u+=v[i]*v[i];w+=v[i]*v[(i+1)%5];}
  good[1346-u][1288-w]=true;
 }
 for(int h=1;h<=11;h++)init(23,h,G[h]);
 for(int d=1;d<=2;d++)init(5,d,F[d]);
 for(int x=0;x<32;x++)for(int y=0;y<32;y++)for(int d=0;d<3;d++)
  common[x][y][d]=__builtin_popcount(x&((y<<d)|(y>>(5-d))));
 V c;
 for(int x:{1,3,5}){
  c[0]=x;generate(c,1,x,((2*x-5)*(2*x-5)-1)/8);
 }
 printf("seeds %zu\n",eligible.size());
 for(int mode:{2,3}){
  stats t[6]={};
  #pragma omp parallel for num_threads(6) schedule(dynamic,8)
  for(int i=0;i<(int)eligible.size();i++)work(eligible[i],mode,t[omp_get_thread_num()]);
  stats z;for(auto y:t){z.rows+=y.rows;z.proj+=y.proj;z.psd+=y.psd;}
  printf("mode %d %lld %lld %lld %.3f\n",mode,z.rows,z.proj,z.psd,omp_get_wtime()-begin);
 }
}
