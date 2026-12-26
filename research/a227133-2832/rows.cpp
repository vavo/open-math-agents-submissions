#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
using namespace std;
#ifdef _OPENMP
#include <omp.h>
#endif
constexpr int N=14,M=1<<N;
int pop[M],req[N][M],base[N],order[M];
bool compatible(int a,int b,int d){
 int m=a&b;
 return !(m&(m>>d));
}
struct Search {
 int row[N];
 vector<int> ways[N+1][N];
 long long nodes=0;
 bool dfs(int depth,int free,int need){
  nodes++;
  int hi=0,p=-1;
  auto &v=ways[depth];
  for(int f=free;f;f&=f-1){
   int j=__builtin_ctz(f);
   if(v[j].empty())return false;
   hi+=pop[v[j][0]];
   if(p<0||v[j].size()<v[p].size())p=j;
  }
  if(hi<need)return false;
  if(p<0)return true;
  free^=1<<p;
  int cap=hi-pop[v[p][0]];
  for(int a:v[p]){
   int target=need-pop[a];
   if(target>cap)break;
   row[p]=a;
   int ub=cap;
   for(int f=free;f;f&=f-1){
    int j=__builtin_ctz(f);
    int d=abs(j-p),s=pop[v[j][0]];
    auto &z=ways[depth+1][j];
    z.clear();
    for(int b:v[j]){
     if(ub-s+pop[b]<target)break;
     if(compatible(a,b,d))z.push_back(b);
    }
    if(z.empty()){ub=target-1;break;}
    ub+=pop[z[0]]-s;
   }
   if(ub>=target && dfs(depth+1,free,target))return true;
  }
  return false;
 }
 void run(int mask){
  int need=113;
  for(int j=0;j<N;j++){
   row[j]=base[j];
   if(mask>>j&1){
    auto &v=ways[0][j];v.clear();
    for(int m:order)if(m!=base[j] && !(req[j][m]&~mask))v.push_back(m);
   }else need-=pop[base[j]];
  }
  if(dfs(0,mask,need)){
   string s;
   for(int r:row)for(int j=0;j<N;j++)s+=char('0'+((r>>j)&1));
   printf("WIN %s\n",s.c_str());fflush(stdout);exit(0);
  }
 }
};
// Peter Karpov, A227133 via rpinho/solved-one, CC BY-SA 4.0
const string seed="0101011011111010111101101001010001110011011100100100011101010011110001111001010100111010100011111001111100010101110010101000111000111100111011100010011011101100110101101001011011110101111101101010";
int main(int argc,char**argv){
 int top=argc>1?atoi(argv[1]):8;
 for(int m=0;m<M;m++){pop[m]=__builtin_popcount(m);order[m]=m;}
 sort(order,order+M,[](int i,int j){return pop[i]>pop[j];});
 for(int transpose=0;transpose<2;transpose++){
  for(int j=0;j<N;j++){
   base[j]=0;
   for(int t=0;t<N;t++)if(seed[transpose?t*N+j:j*N+t]=='1')base[j]|=1<<t;
  }
  for(int j=0;j<N;j++)for(int m=0;m<M;m++){
   req[j][m]=0;
   for(int k=0;k<N;k++)if(k!=j&&!compatible(m,base[k],abs(j-k)))req[j][m]|=1<<k;
  }
  for(int c=1;c<=top;c++){
   auto start=chrono::steady_clock::now();
   long long total=0;
   int cases=0;
   #pragma omp parallel num_threads(6) reduction(+:total,cases)
   {
    Search w;
    #pragma omp for schedule(dynamic,1)
    for(int m=1;m<M;m++)if(pop[m]==c){w.run(m);cases++;}
    total+=w.nodes;
   }
   printf("R %d %d %d %lld %.2f\n",transpose,c,cases,total,chrono::duration<double>(chrono::steady_clock::now()-start).count());fflush(stdout);
  }
 }
}
