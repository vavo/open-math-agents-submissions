#include <array>
#include <vector>
#include <set>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <iostream>
#include <cassert>
using namespace std;
using B=array<unsigned long long,4>;
vector<array<int,3>> edge[196];
vector<B> q;
set<B> seen;
int limit;
struct Walk{
 int occ[196],empty[84];
 B mask;
 void flip(int i){mask[i/64]^=1ULL<<(i%64);}
 void add(int start,int avail,int depth){
  if(depth==limit)return;
  for(int j=start;j<84;j++){
   int p=empty[j];occ[p]=2;flip(p);
   cover(j,0,avail+1,depth);
   occ[p]=0;flip(p);
  }
 }
 void cover(int j,int l,int avail,int depth){
  int p=empty[j];
  auto &v=edge[p];
  for(;l<int(v.size());l++){
   auto a=v[l];
   if(!(occ[a[0]]&&occ[a[1]]&&occ[a[2]]))continue;
   if(depth<limit)for(int x:a)if(occ[x]==1){
    occ[x]=0;flip(x);
    cover(j,l+1,avail-1,depth+1);
    occ[x]=1;flip(x);
   }
   return;
  }
  if(avail>0){
   printf("WIN ");
   for(int a:occ)printf("%d",!!a);
   puts("");fflush(stdout);exit(0);
  }
  if(avail==0 && seen.insert(mask).second)q.push_back(mask);
  if(depth<limit || avail<0)addRest(j+1,avail,depth);
 }
 void addRest(int start,int avail,int depth){
  if(depth<limit){add(start,avail,depth);return;}
  for(int j=start;j<84;j++){
   int p=empty[j];bool ok=true;
   for(auto a:edge[p])if(occ[a[0]]&&occ[a[1]]&&occ[a[2]]){ok=false;break;}
   if(!ok)continue;
   occ[p]=2;flip(p);
   if(avail==-1){
    if(seen.insert(mask).second)q.push_back(mask);
   }else addRest(j+1,avail+1,depth);
   occ[p]=0;flip(p);
  }
 }
 void go(B b){
  mask=b;int k=0;
  for(int p=0;p<196;p++){
   occ[p]=(b[p/64]>>(p%64))&1;
   if(!occ[p])empty[k++]=p;
  }
  assert(k==84);add(0,0,0);
 }
};
int main(int argc,char**argv){
 limit=atoi(argv[1]);
 for(int i=0;i<14;i++)for(int j=0;j<14;j++)
 for(int x:{-1,1})for(int y:{-1,1})for(int d=1;d<14;d++){
  int a=i+d*x,b=j+d*y;
  if(min(a,b)<0||max(a,b)>=14)break;
  edge[i*14+j].push_back({i*14+b,a*14+j,a*14+b});
 }
 string s;
 while(cin>>s){
  B b{};
  for(int j=0;j<196;j++)if(s[j]=='1')b[j/64]|=1ULL<<(j%64);
  if(seen.insert(b).second)q.push_back(b);
 }
  for(int i=0;i<int(q.size());i++){
   if(q.size()>200000)return 2;
   Walk w;w.go(q[i]);
  }
 for(auto b:q){
  for(int i=0;i<196;i++)putchar('0'+((b[i/64]>>(i%64))&1));
  puts("");
 }
 fprintf(stderr,"limit %d states %zu\n",limit,q.size());
}
