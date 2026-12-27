#include <algorithm>
#include <cstdlib>
#include <vector>
#include <cstdio>
using namespace std;
// Report which delays among the most recent H fresh records could still be omitted.
int main(int argc,char**argv){
 int T=atoi(argv[1]);
 vector<int> c(1000),hit(1000),born(1000,-1),live{4},s,rec,miss(T+2),ptr(1000),wait(1000);
 c[4]=1;born[4]=0;
 int hmax=4;
 for(int t=0;t<=T;++t){
   int h=0;
   for(int l:live)h=max(h,c[l]);
   if(h>=int(c.size())){c.resize(h*2+8);hit.resize(c.size());born.resize(c.size(),-1);ptr.resize(c.size());wait.resize(c.size());}
   if(h>hmax)rec.push_back(h),hmax=h;
   s.clear();
   for(int l:live)if(!hit[c[l]]++)s.push_back(c[l]);
   for(int l:live)++c[l];
   for(int v:s){
     if(born[v]<0)born[v]=t+1,live.push_back(v);
     if(v>4&&ptr[v]<=1&&ptr[v]+hit[v]>=2)wait[v]=t+1-born[v];
     c[v]+=hit[v];ptr[v]+=hit[v];hit[v]=0;
   }
   if((t>=8&&(t&(t-1))==0)||t==T){
     int count=0, sum=0,maxwait=0,lt=0,mt=0,cnt=0;
     for(int v:rec)if(born[v]>t/2 && born[v]<=t*3/4){
        ++count;
        int w=ptr[v]==1 ? t+2-born[v] : wait[v];
        maxwait=max(maxwait,w);lt+=w;mt=max(mt,ptr[v]);sum+=ptr[v];
        cnt+=w>t/32;
     }
     printf("T=%d middle records=%d delayMean=%.3f max=%d aboveT/32=%d hitsMean=%.3f max=%d\n",t,count,lt/double(count),maxwait,cnt,sum/double(count),mt);
   }
 }
}
