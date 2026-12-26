#include <cstdio>
#include <vector>
#include <cmath>
#include <numeric>
#include <algorithm>
#include <cstring>
#include <omp.h>
using namespace std;
using I=long long;
using U=__int128_t;
using W=unsigned long long;
#include "triples.h"
static const int Q=1500, P=173, K=23;
static int primes[]={31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173};
vector<int> R,S;
int main(){
 for(int r=1;r<=Q;r++)for(int s=1;s*r<=Q;s++)if(gcd(r,s)==1){R.push_back(r);S.push_back(s);}
 int N=R.size(),L=(N+63)/64;
 printf("PAIRS %d\n",N);
 #pragma omp parallel for num_threads(6) schedule(dynamic,1)
 for(int i=0;i<int(sizeof(triples)/sizeof(triples[0]));i++){
  auto v=triples[i];
  U a=v[0],b=v[1],c=v[2],D=(b*b-a*a)/2,H=2*(c*c-a*a);
  vector<U> F={1};
  for(int j=0;j<v[3];j++){
   int n=F.size();
   for(int h=0;h<v[5+2*j];h++)for(int k=0;k<n;k++)F.push_back(F[F.size()-n]*v[4+2*j]);
  }
  vector<W> m(K*(P+1)*L);
  int q[K],k=0;
  for(int p:primes){
   if(D%p==0||H%p==0||(4*D-H)%p==0)continue;
   q[k]=p;
   int inv[P+1]={0,1};bool sq[P+1]={};
   for(int t=2;t<p;t++)inv[t]=p-(p/t)*inv[p%t]%p;
   for(int t=0;t<p;t++)sq[t*t%p]=true;
   vector<W> row((p+1)*L);
   for(int j=0;j<N;j++){
    int z=R[j]*inv[S[j]%p]%p;
    row[z*z%p*L+j/64]|=1ULL<<(j%64);
   }
   for(int t=1;t<p;t++){
    int z=(t-int(D%p)*inv[t])%p;
    if(!sq[(z*z+int(H%p))%p])continue;
    for(int f=1;f<p;f++){
     W* u=&m[(k*(P+1)+f)*L];W* x=&row[(t*inv[f]%p)*L];
     for(int j=0;j<L;j++)u[j]|=x[j];
    }
   }
   for(int f=1;f<p;f++)for(int j=0;j<L;j++)m[(k*(P+1)+f)*L+j]|=row[j];
   if(++k==K)break;
  }
  I checked=0,left=0;
  for(int h=0;h<int(F.size());h++){
   U f=F[h],g=D/f;
   if(f>g)continue;
   checked++;
   W* ptr[K];
   for(int j=0;j<k;j++)ptr[j]=&m[(j*(P+1)+int(f%q[j]))*L];
   for(int t=0;t<L;t++){
    W w=~0ULL;
    for(int j=0;j<k&&w;j++)w&=ptr[j][t];
    while(w){
     int l=64*t+__builtin_ctzll(w);w&=w-1;
     if(l>=N)continue;
     int r=R[l],s=S[l];
     if(gcd(int(g%r),r)!=1||gcd(int(f%s),s)!=1)continue;
     left++;
     printf("C %d %d %d %d\n",i,h,r,s);
    }
   }
  }
  printf("G %d %lld %lld %d\n",i,checked,left,k);
  fflush(stdout);
 }
 printf("END\n");
}
