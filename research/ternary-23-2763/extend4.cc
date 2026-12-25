#include <omp.h>
thread_local unsigned char D[N];
void addpos(int h){
 for(int x=0;x<N;x++){
  int b=sum(x,h),c=minus3(x,h);
  D[x]=min((int)D[x],1+(int)min(D[b],D[c]));
 }
}
void work(int id,int u,int v){
 copy(dista,dista+N,D);
 addpos(u);addpos(v);
 vector<int> holes;
 for(int x=1;x<N;x++)if(D[x]>=9)holes.push_back(x);
 long long pairs=0,trials=0;
 for(int i=0;i<holes.size();i++){
  int a=holes[i];if(a>inv[a])continue;
  vector<int> adj;
  for(int j=i+1;j<holes.size();j++){
   int b=holes[j];
   if(D[minus3(a,b)]>=9&&D[sum(a,b)]>=8)adj.push_back(b);
  }
  pairs+=adj.size();
  for(int j=0;j<adj.size();j++){
   int b=adj[j],p=sum(a,b),m=minus3(a,b);
   for(int k=j+1;k<adj.size();k++){
    int c=adj[k];
    if(D[minus3(b,c)]<9||D[sum(b,c)]<8)continue;
    trials++;
    if(D[sum(p,c)]>=8&&D[minus3(p,c)]>=7&&D[sum(m,c)]>=7&&D[minus3(m,c)]>=7){
     printf("WITNESS %d %d %d %d %d %d\n",id,u,v,a,b,c);fflush(stdout);return;
    }
   }
  }
 }
 printf("done %d %d %d %zu %lld %lld\n",id,u,v,holes.size(),pairs,trials);fflush(stdout);
}
int tasks[][3]={TASKS};
int main(){
 prep();
 for(int id=1;id<=3;id++){
  init(id);
  #pragma omp parallel for num_threads(6) schedule(dynamic)
  for(int j=0;j<int(sizeof(tasks)/sizeof(tasks[0]));j++)
   if(tasks[j][0]==id)work(id,tasks[j][1],tasks[j][2]);
 }
}
