#include <algorithm>
#include <cmath>
#include <cstdio>
#include <random>
using namespace std;
thread_local mt19937 g;
const int n=36;
thread_local int a[3][n],col[n];
int start[36][4]={{9,0,8,3},
{6,0,6,4},
{5,0,9,5},
{7,1,9,3},
{5,1,5,4},
{6,1,7,5},
{8,2,7,3},
{4,2,4,4},
{9,2,4,5},
{5,3,5,3},
{1,3,8,4},
{3,3,6,5},
{1,5,0,3},
{2,4,0,4},
{2,8,0,5},
{4,4,1,3},
{9,9,1,4},
{7,7,1,5},
{6,8,2,3},
{3,6,2,4},
{4,9,2,5},
{3,6,3,3},
{7,7,3,4},
{8,5,3,5},
{8,9,6,0},
{9,6,5,1},
{6,5,4,2},
{7,4,7,0},
{2,5,7,1},
{3,4,5,2},
{5,6,8,0},
{1,8,9,1},
{2,9,8,2},
{1,8,4,0},
{4,7,6,1},
{8,7,9,2}};
int loss(){
 int cost=0;
 for(int h=0;h<3;h++){
  int m[3][10]={};
  for(int j=0;j<8;j++)for(int r=0;r<3;r++)
   m[r][a[r][3*j+h]] |= 1<<j;
  for(int l=0;l<3;l++){
   int adj[8]={};
   for(int i=24+l;i<36;i+=3){
    int u=m[0][a[0][i]]|m[1][a[1][i]]|m[2][a[2][i]];
    for(int v=u;v;v&=v-1)adj[__builtin_ctz(v)]|=u;
   }
   for(int j=0;j<3;j++){
    int seen=17<<j, todo=seen;
    while(todo){
     int z=adj[__builtin_ctz(todo)]&~seen;
     seen|=z;todo=(todo&(todo-1))|z;
    }
    for(int t=j+1;t<4;t++)cost+=!(seen&(17<<t));
   }
  }
 }
 return cost;
}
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
 return p*3+loss();
}

void run(int k){
 g.seed(143656+k);
 for(int i=0;i<n;i++){
  col[i]=start[i][3];
  for(int j=0;j<3;j++)a[j][i]=start[i][j];
 }
 int s=score(), best=s, saved[3][36];
 copy_n(&a[0][0],108,&saved[0][0]);
 for(int t=0;t<1800000 && s;t++){
  if(t%90000==0){copy_n(&saved[0][0],108,&a[0][0]);s=best;}
  int r=g()%3,x=g()%n,y=g()%n;
  if((r==1&&(x<12||y<12))||(r==2&&((x>=12&&x<24)||(y>=12&&y<24))))continue;
  if(a[r][x]==a[r][y])continue;
  swap(a[r][x],a[r][y]);
  int u=score();
  double T=(1.0+k%5*.7)*(1.02-(t%90000)/90000.0);
  if(u>s&&g()/4294967296.0>exp((s-u)/T))swap(a[r][x],a[r][y]);
  else s=u;
  if(s<best){best=s;copy_n(&a[0][0],108,&saved[0][0]);}
 }
 #pragma omp critical
 {
  printf("R %d %d",k,best);
  for(int i=0;i<n;i++)printf(" %d%d%d%d",saved[0][i],saved[1][i],saved[2][i],col[i]);
  puts("");fflush(stdout);
 }
}
int main(){
 #pragma omp parallel for num_threads(8) schedule(dynamic)
 for(int k=0;k<48;k++)run(k);
}
