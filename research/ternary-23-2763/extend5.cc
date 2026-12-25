#include <omp.h>
thread_local unsigned char D[N];
void addpos(int h){
 for(int x=0;x<N;x++){
  int b=sum(x,h),c=minus3(x,h);
  D[x]=min((int)D[x],1+(int)min(D[b],D[c]));
 }
}
bool pairpass(int a,int b){
 return D[minus3(a,b)]>=9&&D[sum(a,b)]>=8;
}
bool trip(int a,int b,int c){
 int p=sum(a,b),m=minus3(a,b);
 return D[sum(p,c)]>=8&&D[minus3(p,c)]>=7&&D[sum(m,c)]>=7&&D[minus3(m,c)]>=7;
}
bool quad(int a,int b,int c,int d){
 for(int s=0;s<8;s++){
  int t=sum(sum(a,s&1?b:inv[b]),sum(s&2?c:inv[c],s&4?d:inv[d]));
  if(D[t]<6+(__builtin_popcount(s)==1))return false;
 }
 return true;
}
void work(int id,int u){
 copy(dista,dista+N,D);
 addpos(u);
 vector<int> holes;
 for(int x=1;x<N;x++)if(D[x]>=9)holes.push_back(x);
 long long pairs=0,trials=0,trips=0,quads=0;
 for(int i=0;i<holes.size();i++){
  int a=holes[i];if(a>inv[a])continue;
  vector<int> adj;
  for(int j=i+1;j<holes.size();j++){
   int b=holes[j];
   if(pairpass(a,b))adj.push_back(b);
  }
  pairs+=adj.size();
  for(int j=0;j<adj.size();j++){
   int b=adj[j];
   vector<int> common;
   for(int k=j+1;k<adj.size();k++){
    int c=adj[k];
    if(!pairpass(b,c))continue;
    trials++;
    if(!trip(a,b,c))continue;
    trips++;
    for(int d:common){
     if(!pairpass(c,d)||!trip(a,c,d)||!trip(b,c,d))continue;
     quads++;
     if(quad(a,b,c,d)){
      printf("WITNESS %d %d %d %d %d %d\n",id,u,a,b,c,d);fflush(stdout);return;
     }
    }
    common.push_back(c);
   }
  }
 }
 printf("done %d %d %zu %lld %lld %lld %lld\n",id,u,holes.size(),pairs,trials,trips,quads);fflush(stdout);
}
int tasks[][3]={TASKS};
int main(){
 prep();
 for(int id=1;id<=3;id++){
  init(id);
  #pragma omp parallel for num_threads(6) schedule(dynamic)
  for(int j=0;j<int(sizeof(tasks)/sizeof(tasks[0]));j++)
   if(tasks[j][0]==id)work(id,tasks[j][1]);
 }
}
