#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
constexpr int N=8192, B=N*N, T=8;
int sf[18*N+1], ways[T][B/8], sparse[T][B/8];
vector<int> divs[N+1];
int small(int a,int b){
  if(a==b)return 1;
  int g=gcd(a,b);return (a/g)*(b/g);
}
int main(){
  memset(ways,0x7f,sizeof ways);
  memset(sparse,0x7f,sizeof sparse);
  iota(sf,sf+18*N+1,0);
  for(int i=2;i*i<=18*N;i++) for(int j=i*i;j<=18*N;j+=i*i)
    while(sf[j]%(i*i)==0) sf[j]/=i*i;
  for(int i=1;i<=N;i++)for(int j=i;j<=N;j+=i)divs[j].push_back(i);
  double t=omp_get_wtime();
  #pragma omp parallel for schedule(dynamic,4) num_threads(T)
  for(int x=1;x<N;x++){
    int tid=omp_get_thread_num();
    for(int y=1;y*y+x*x<B;y++){
      if(x%4==0||y%4==0||((x|y)&1)==0)continue;
      int g=gcd(sf[x],sf[y]),u=sf[x]/g,v=sf[y]/g,q=u*v;
      for(int i:divs[u])for(int j:divs[v]){
        int d=i*j,e=q/d;
        for(int b=1;b*d<=N && b*e<=18*N;b++){
          if(sf[b]!=b || gcd(q,b)!=1)continue;
          int D=d*b,E=e*b;
          if(D%2==0&&((x&y)&1)==0)continue;
          for(int r=1;D*r*r<=N;r+=2){
            int z=D*r*r,a=x*x+y*y+z*z;
            if(a>=B)break;
            int h0=x+9*y+11*z;
            for(int s=1;E*s*s<=18*N;s++){
              int diff=E*s*s-h0;
              if(diff<=0 || diff%10)continue;
              int w=diff/10,n=a+w*w;
              if(n>=B)break;
              if(n%8!=7)continue;
              int &best=ways[tid][n/8], &coord=sparse[tid][n/8];
              coord=min(coord,min(min(x,y),min(z,w)));
              if(best==1)continue;
              if(q==1||sf[x]==D||sf[y]==D)best=1;
              else best=min(min(q,best),min(small(sf[x],D),small(sf[y],D)));
            }
          }
        }
      }
    }
  }
  map<int,int> freq;
  int m=0,mcoord=0;
  for(int n=7;n<B;n+=8){
    int c=INT_MAX,p=INT_MAX;
    for(int j=0;j<T;j++)c=min(c,ways[j][n/8]),p=min(p,sparse[j][n/8]);
    if(c>m)printf("twist maximum %d at %d\n",c,n),m=c;
    if(p>mcoord)printf("coordinate maximum %d at %d\n",p,n),mcoord=p;
    freq[c]++;
    if(c>1)printf("residual %d %d %d\n",n,c,p);
  }
  for(auto [k,v]:freq)printf("q %d count %d\n",k,v);
  printf("elapsed %.3f\n",omp_get_wtime()-t);
}
