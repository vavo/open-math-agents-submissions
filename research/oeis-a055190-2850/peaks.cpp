#include <cstdlib>
#include <algorithm>
#include <vector>
#include <cstdio>
using namespace std;
int main(int argc,char**argv){
 int T=atoi(argv[1]);
 vector<int> c(1000),hit(1000),born(1000,-1),skip(1000),live{4};
 c[4]=1;born[4]=0;
 long long maxgap=0;int maxdelay=0,solo=0;
 for(int t=0;t<=T;++t){
   int h=0,j=0,id=0,prior=live.size();
   for(int l:live){int v=c[l];if(v>h)j=h,h=v,id=l;else if(v>j)j=v;}
   if(h+1>=(int)c.size()){c.resize(h*2+8);hit.resize(c.size());born.resize(c.size(),-1);skip.resize(c.size());}
   for(int l:live)++hit[c[l]];
   for(int i=0;i<prior;++i)++c[live[i]];
   for(int i=0;i<prior;++i){
      int v=c[live[i]]-1;
      if(born[v]<0){born[v]=t+1;live.push_back(v);if(hit[v]==1)solo++;}
      else if(c[v]==t+2-born[v])maxdelay=max(maxdelay,t+1-born[v]);
   }
   for(int i=0;i<prior;++i) if(hit[c[live[i]]-1]) {skip[i]=c[live[i]]-1;}else skip[i]=0;
   for(int i=0;i<prior;++i){int v=skip[i];c[v]+=hit[v];hit[v]=0;}
   maxgap=max<long long>(maxgap,h-j);
   if(t<12||(t&&(t&(t-1))==0)||t==T)printf("%d N=%zu top %d/%d id%d gap=%d max%lld maxdelay=%d solo=%d l1,2,3,4,5=%d %d %d %d %d\n",t,live.size(),h,j,id,h-j,maxgap,maxdelay,solo,c[1],c[2],c[3],c[4],c[5]);
 }
}
