#include <omp.h>
int rootIndex[N];
#define D dista
#include "checks"
bool quint(int a,int b,int c,int d,int e){
 for(int s=0;s<16;s++){
  int t=sum(a,sum(sum(s&1?b:inv[b],s&2?c:inv[c]),sum(s&4?d:inv[d],s&8?e:inv[e])));
  if(D[t]<5+(__builtin_popcount(s)==0||__builtin_popcount(s)==3))return false;
 }
 return true;
}
void search(vector<int>& holes,vector<int>& seeds){
 printf("start %d %zu %zu\n",id,holes.size(),seeds.size());fflush(stdout);
 long long edges=0,tri=0,quadruples=0,quints=0,done=0;
 #pragma omp parallel for schedule(dynamic) num_threads(6) reduction(+:edges,tri,quadruples,quints)
 for(int ii=0;ii<int(seeds.size());ii++){
  int a=seeds[ii];vector<int> adj,bs,cs;
  auto compatible=[&](int x,int y){
   int t=minus3(x,y);
   return D[t]>=9&&rootIndex[t]<=a&&D[sum(x,y)]>=8;
  };
  for(int b:holes)if(rootIndex[b]<=a&&compatible(a,b))adj.push_back(b);
  edges+=adj.size();
  for(int j=0;j<adj.size();j++){
   int b=adj[j];bs.clear();
   for(int k=j+1;k<adj.size();k++){
    int c=adj[k];
    if(compatible(b,c)&&trip(a,b,c))bs.push_back(c);
   }
   tri+=bs.size();
   for(int k=0;k<bs.size();k++){
    int c=bs[k];cs.clear();
    for(int l=k+1;l<bs.size();l++){
     int d=bs[l];
     if(!compatible(c,d)||!trip(a,c,d)||!trip(b,c,d)||!quad(a,b,c,d))continue;
     quadruples++;
     for(int e:cs){
      if(!compatible(d,e)||!trip(a,d,e)||!trip(b,d,e)||!trip(c,d,e))continue;
      quints++;
      if(quad(a,b,d,e)&&quad(a,c,d,e)&&quad(b,c,d,e)&&quint(a,b,c,d,e)){
       printf("WITNESS %d %d %d %d %d %d\n",id,a,b,c,d,e);fflush(stdout);
      }
     }
     cs.push_back(d);
    }
   }
  }
  #pragma omp critical
  {
   if((++done)%100==0){printf("progress %d %lld\n",id,done);fflush(stdout);}
  }
 }
 printf("done %d %lld %lld %lld %lld %lld\n",id,done,edges,tri,quadruples,quints);fflush(stdout);
}
