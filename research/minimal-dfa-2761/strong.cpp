#include <algorithm>
#include <array>
#include <random>
#include <iostream>
#include <ctime>
#include <vector>
#include <omp.h>
using namespace std;
using U=unsigned long long;
using A=array<int,11>;
struct S{
 int n,p,idx[11][11],x[55],y[55]; U all;
 mt19937 rng; A a[13];U pre[13][56],cnt=0,tries=0,variants=0;
 int rnd(int m){return rng()%m;}
 void put(int j,A b){
  a[j]=b;fill(pre[j],pre[j]+p+1,0);
  for(int i=0;i<p;i++)pre[j][idx[b[x[i]]][b[y[i]]]]|=1ULL<<i;
 }
 U dead(int k,int skip){
  U todo=1ULL<<p,seen=todo;
  while(todo){
   int t=__builtin_ctzll(todo);todo&=todo-1;
   U b=0;for(int j=0;j<k;j++)if(j!=skip)b|=pre[j][t];
   todo|=b&~seen;seen|=b;
   if((seen&all)==all)return 0;
  }
  return all&~seen;
 }
 bool check(int k,int skip=-1){
  if(dead(k,-1))return false;
  for(int j=0;j<k;j++)if(j!=skip&&!dead(k,j))return false;
  return true;
 }
 bool strongly(){
  for(int h=0;h<n;h++){
   int r=1<<h,old=0;
   while(r!=old){
    old=r;for(int i=0;i<n;i++)if((r>>i)&1)for(int j=0;j<n;j++)r|=1<<a[j][i];
   }
   if(r!=(1<<n)-1)return false;
  }
  return true;
 }
 void log(string status){
  #pragma omp critical
  {
   cout<<status<<" n "<<n<<" rounds "<<cnt<<" viable "<<variants<<" pairs "<<tries<<" ";
   for(int j=0;j<n+(status=="FOUND");j++){
    for(int i=0;i<n;i++)cout<<char('0'+a[j][i]);cout<<' ';
   }cout<<endl;
  }
 }
 A mutate(A b){
  int i=rnd(n),j=rnd(n);
  if(rnd(2))swap(b[i],b[j]);else b[i]=j;
  return b;
 }
 void run(int size,int seed){
  rng.seed(seed);n=size;p=0;
  for(int i=0;i<n;i++)for(int j=0;j<i;j++){
   x[p]=i;y[p]=j;idx[i][j]=idx[j][i]=p++;
  }
  all=(1ULL<<p)-1;
  for(int i=0;i<n;i++)idx[i][i]=p;
  A id{};for(int i=0;i<n;i++)id[i]=i;
  double start=omp_get_wtime(); int strong=0;
  while(omp_get_wtime()-start<180){
   for(int j=0;j<n;j++){
    A b=id;
    if(!j)b[1]=0;else if(true)swap(b[0],b[j]);else b[j]=rnd(j);
    put(j,b);
   }
   if(!check(n))abort();
   for(int r=0;r<600;r++){
    ++cnt;
    int t=rnd(n);A old=a[t],next=old;
    vector<A> v;
    U sets[11];for(int j=0;j<n;j++)sets[j]=dead(n,j);
    for(int trial=0;trial<80;trial++){
     A b=trial%4?old:(rnd(2)?a[rnd(n)]:id);
     int s=1+rnd(3);while(s--)b=mutate(b);
     if(b==old||b==id)continue;
     bool good=true;
     for(int j=0;j<n&&good;j++)if(j!=t){
      U w=sets[j];while(w){
       int z=__builtin_ctzll(w);w&=w-1;
       if(!(sets[j]>>idx[b[x[z]]][b[y[z]]]&1)){good=false;break;}
      }
     }
     if(!good&&rnd(5))continue;
     put(t,b);
     if(!dead(n,-1)){
      if(good||check(n,t)){put(t,b);if(strongly())next=b;}
     }else if(find(v.begin(),v.end(),b)==v.end())v.push_back(b);
    }
    variants+=v.size();
    for(int i=0;i<int(v.size());i++){
     put(t,v[i]);
     for(int j=0;j<i;j++){
      put(n,v[j]);tries++;
      if(check(n+1)){log("FOUND");exit(0);}
     }
    }
    put(t,next);if(next!=old&&!strongly()){next=old;put(t,next);}
    if(next!=old&&strongly()&&strong<3){strong++;log("strong");}
    if(cnt%25000==0)log("search");
   }
  }
  log("end");
 }
};
int main(){
 #pragma omp parallel num_threads(6)
 {
  int j=omp_get_thread_num();S s;s.run(7+j%5,87152+j);
 }
}
