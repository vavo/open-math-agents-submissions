#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <vector>
#include <omp.h>
using namespace std;
atomic<bool> win{false};
constexpr int N=196;
struct Anneal {
 int id[N],wt[N]={},n=0,score=0;
 vector<vector<int>> edges;
 vector<int> adj[N],left;
 int have[N]={},delta[N]={};
 mt19937 r;
 void make(int type,int lane){
  r.seed(917823+lane*31);
  fill(id,id+N,-1);
  for(int p=0;p<N;p++)if(id[p]<0){
   int a=p/14,b=p%14;
   int q=type==0?b*14+a:195-p;
   id[p]=id[q]=n;
   wt[n++]=1+(p!=q);
  }
  set<vector<int>> done;
  for(int d=1;d<14;d++)for(int a=0;a+d<14;a++)for(int b=0;b+d<14;b++){
   int p=14*a+b;
   vector<int> e={id[p],id[p+d],id[p+d*14],id[p+d*15]};
   sort(e.begin(),e.end());e.erase(unique(e.begin(),e.end()),e.end());
   if(!done.insert(e).second)continue;
   for(int j:e)adj[j].push_back(edges.size());
   edges.push_back(e);left.push_back(e.size());
  }
 }
 void flip(int i){
  int h=have[i]? -1:1;
  score+=wt[i]*h;have[i]^=1;
  for(int j:adj[i]){
   left[j]-=h;
   if(left[j]==1+int(h<0))for(int k:edges[j])if(!have[k]&&k!=i)delta[k]+=h;
  }
 }
 string pattern(){
  string s;for(int x:id)s+=char(48+have[x]);return s;
 }
 void run(int lane,double end){
  int best=0,seen=0;
  long long tries=0;
  double low=0.12,high=0.69;
  int period=lane%3==0?80000:lane%3==1?350000:1500000;
  uniform_real_distribution<double> unif;
  for(int it=0;!win && omp_get_wtime()<end;it++){
   for(int k=0;k<n;k++)if(have[k])flip(k);
   for(int j=0;j<200;j++){
    double T=high*pow(low/high,j/200.);
    double drop=exp(-1/T);
    for(int k=0;k<period/200;k++){
     tries++;
     int i=r()%n;
     if(have[i]){
      if(unif(r)<(wt[i]==2?drop*drop:drop))flip(i);
     }else{
      if(delta[i]){
       if(delta[i]>3 || r()%2)continue;
       int hit[3],m=0,cost=0;
       for(int e:adj[i])if(left[e]==1){
        bool met=false;
        for(int j:edges[e])for(int l=0;l<m;l++)if(j==hit[l])met=true;
        if(met)continue;
        auto &a=edges[e];int t;
        do t=a[r()%a.size()];while(t==i);
        hit[m++]=t;cost+=wt[t];
       }
       if(cost>wt[i]&&unif(r)>pow(drop,cost-wt[i]))continue;
       for(int l=0;l<m;l++)flip(hit[l]);
      }
      assert(!delta[i]);flip(i);
      if(score>best || (score==112 && seen<48 && r()%100==0)){
       best=max(score,best);
       if(score>=112){
        assert(*min_element(left.begin(),left.end())>0);
        printf("S %d %d %lld %s\n",lane,score,tries,pattern().c_str());fflush(stdout);
        seen++;
        if(score>112){win=true;return;}
       }
      }
     }
    }
   }
  }
  printf("END %d %d %lld %d\n",lane,best,tries,seen);fflush(stdout);
 }
};
int main(){
 double end=omp_get_wtime()+203;
 #pragma omp parallel for num_threads(6)
 for(int i=0;i<6;i++){Anneal a;a.make(i/3,i);a.run(i,end);}
}
