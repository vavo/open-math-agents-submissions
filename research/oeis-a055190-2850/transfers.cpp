#include <algorithm>
#include <vector>
#include <cstdio>
#include <cstdlib>
using namespace std;
int main(int argc,char**argv){
 int T=atoi(argv[1]);
 vector<int> c(128),hit(128),live{4},s;
 c[4]=1;
 long long E=0,D=0,smallE=0,smallD=0;
 int h=0,two=0,last=0;
 for(int t=0;t<T;++t){
   s.clear();
   int hi=0;
   for(int l:live)hi=max(hi,c[l]);
   if(hi>=int(c.size())){c.resize(2*hi+8);hit.resize(c.size());}
   for(int l:live)if(!hit[c[l]]++)s.push_back(c[l]);
   int U=0,V=0;
   for(int v:s){U+=!c[v]&&hit[v]==2; V+=c[v]==1;}
   if(t && c[1]+D!=c[2]+(c[2]>0)+hit[2]+E)return 1;
   if(t>=2 && hit[2]+last!=two+h)return 2;
   h=U;two=hit[1];last=V;
   if(t>=1 && !(t&(t-1)))printf("%d %lld %lld %lld %lld %lld %lld\n",t,D,E,E-D,D-smallD,E-smallE,E-D-(smallE-smallD)),smallE=E,smallD=D;
   E+=V;D+=U;
   for(int l:live)++c[l];
   for(int v:s){if(!c[v])live.push_back(v);c[v]+=hit[v];hit[v]=0;}
 }
}
