#include <algorithm>
#include <vector>
#include <map>
#include <cstdio>
#include <cstdlib>
using namespace std;
using V=vector<int>;
int a[10],raw[10],num[10],m,d;
map<int,map<int,int>> graph;
int code(int *v){
 int r=0;
 for(int i=d;i>=1;i--)r=r*(m+1)+min(m,v[i]);
 return r;
}
void process(int l,int odd){
 int b[10]={},c=0;
 for(int j=0;j<2*l-odd;j++){
  int k=min(j,2*l-odd-1-j);
  int s=raw[k],n=num[k],t=s+c;
  if(t%10>d)return;
  b[t%10]++;
  c=t/10;
  if(n>1){
   if((s+c)%10>d)return;
   b[(s+c)%10]+=n-1;
  }
 }
 b[1]+=c;int w=c-b[0];
 auto &adj=graph[code(a)];int v=code(b);
 if(m==3){adj[v]|=1<<max(0,w+1);return;}
 auto p=adj.emplace(v,w);
 if(!p.second)p.first->second=max(p.first->second,w);
}
void dfs(int mask,int l){
 if(!mask){process(l,0);return;}
 int x=1+__builtin_ctz(mask),y=32-__builtin_clz(mask);
 raw[l]=x+y;
 if(x==y){
  for(int k=1;k<=m+1;k++){
   a[x]+=k;num[l]=k;process(l+1,1);a[x]-=k;
  }
  return;
 }
 int i=mask^(1<<(x-1)),j=mask^(1<<(y-1));
 for(int k=1;k<=m+1;k++){
  a[x]+=k;a[y]+=k;num[l]=k;
  dfs(i,l+1);dfs(j,l+1);dfs(i&j,l+1);
  a[x]-=k;a[y]-=k;
 }
}
int main(int argc,char** argv){
 m=atoi(argv[1]);d=atoi(argv[2]);
 for(int i=3;i<argc;i++)dfs(atoi(argv[i]),0);
 for(auto& [u,e]:graph)for(auto [v,w]:e)printf("%d %d %d\n",u,v,w);
}
