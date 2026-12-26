#include <bits/stdc++.h>
using namespace std;
constexpr int N=30000, M=3000000;
int c[M],h[M],born[M],p[N+1],ranker[M],src[N+1],prevsrc[M],vis[M];
struct Mark{int skip,time,rank,source;};
vector<Mark> marks[N+1];
int main(){
 c[4]=1;
 int last=4;
 for(int t=0;t<=N;t++){
  for(int x=1;x<=last;x++)if(c[x]){
   int v=c[x];assert(v<M);h[v]++;
   if(v>p[t])p[t]=v,src[t]=x;
   if(born[v] && t-born[v]<=N/4)prevsrc[v]=x;
  }
  if(p[t]>4){assert(p[t]>last);born[p[t]]=t;last=p[t];}
  for(int x=1;x<=last;x++){
   if(int s=born[x];s && h[x] && t-s<=N/4){
    for(int i=0;i<h[x];i++){
     int r=++ranker[x],m=t-s+r-1;
     if(r>1 && m<=N/4)marks[s].push_back({m,t,r,(h[x]==1?prevsrc[x]:0)});
    }
   }
   c[x]+=(c[x]>0)+h[x];h[x]=0;
  }
  if(t%5000||t<5000)continue;
  int w=t/4,lo=t/2,hi=3*t/4;
  vector<int> mult(w+1),over(w+1),chain(w+1),tag(w+1);
  int fail=0,eq=0,diff=0,same=0,sim=0,cc=0,empty=0,best=0,run=0,at=0,se=0;
  vector<Mark> prv(w+1);
  for(int s=lo;s<hi;s++){
   bool bad=false;int count=0;
   for(auto a:marks[s]){
    int m=a.skip;if(m>w)break;
    count++;mult[m]++;
    bool paired=tag[m]==s-1;
    chain[m]=paired?chain[m]+1:1;
    if(chain[m]>run)run=chain[m],at=m,se=s;
    if(paired){
     bad=true;cc++;over[m]++;
     if(a.rank==prv[m].rank)eq++;else diff++;
     if(!a.source||!prv[m].source)sim++;else if(prv[m].source==a.source)same++;
    }
    tag[m]=s;prv[m]=a;
   }
   best=max(best,count);fail+=bad;empty+=!count;
  }
  cout<<t<<" window "<<w<<" maxMarks "<<best<<" empty "<<empty<<" maxFreq "<<*max_element(mult.begin(),mult.end())<<" maxPairFreq "<<*max_element(over.begin(),over.end())<<" badPairs "<<fail<<" coSkips "<<cc<<" equalRank "<<eq<<" diffRank "<<diff<<" sameSource "<<same<<" ties "<<sim<<" run "<<run<<" at "<<at<<" end "<<se<<endl;
 }
}
