#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
constexpr int N=8192, B=N*N, T=8;
int sf[18*N+1], ways[T][B/8], sparse[T][B/8];
vector<int> divs[N+1];
int main(){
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
              ways[tid][n/8]++;
              if(q==1||sf[x]==D||sf[y]==D) sparse[tid][n/8]++;
            }
          }
        }
      }
    }
    if(x%1024==1)fprintf(stderr,"x %d elapsed %.2f\n",x,omp_get_wtime()-t);
  }
  long long total=0;
  for(int k=3;k<=26;k++){
    int low=1<<k,high=low*2,mn=INT_MAX,arg=0,holes=0,unpaired=0;
    if(k==3)low=0;
    if(high>B)break;
    for(int n=low+7;n<high;n+=8){
      int c=0,p=0;
      for(int j=0;j<T;j++)c+=ways[j][n/8],p+=sparse[j][n/8];
      total+=c;
      if(n<=10000)printf("ref %d %d\n",n,c);
      if(!c && ++holes<=10)printf("hole %d\n",n);
      if(!p)unpaired++;
      if(c<mn)mn=c,arg=n;
    }
    printf("below %d min %d at %d holes %d no_equal_pair %d\n",high,mn,arg,holes,unpaired);
  }
  printf("total %lld elapsed %.3f\n",total,omp_get_wtime()-t);
}
