#include <bits/stdc++.h>
using namespace std;
constexpr int T=20000, M=3000000;
int c[M],h[M],born[M],record[T+1],runner[T+1];
vector<int> skipped[T+1];
int main(){
 c[4]=1;
 int last=4;
 long long mass=1;
 for(int t=0;t<=T;t++){
  int p=0,q=0,n=0;
  long long sum=0;
  for(int x=1;x<=last;x++)if(c[x]){
   int v=c[x];n++;sum+=v;
   if(v>=p)q=p,p=v;else q=max(q,v);
   assert(v<M);h[v]++;
  }
  assert(sum==mass);mass+=2*n;
  record[t]=p;runner[t]=q;
  if(p>4){assert(p>last);born[p]=t;}
  last=max(last,p);
  for(int x=1;x<=last;x++){
   if(int s=born[x]){
    int l=c[x]+1,r=c[x]+h[x];
    if(s==t)r--;
    for(int a=l;a<=min(r,T-s);a++)skipped[s].push_back(a);
   }
   c[x]+=(c[x]>0)+h[x]; h[x]=0;
  }
  if(t<1000||t%1000)continue;
  int one=0,rankgap=0,best[5]={},where[5]={};
  for(int s=t/2;s<3*t/4;s++){
   int bound=t/4-4;
   vector<int> inter=skipped[s];
   for(int k=1;k<=4;k++){
    if(k>1){
     vector<int> u;auto &v=skipped[s+k-1];
     set_intersection(inter.begin(),inter.end(),v.begin(),v.end(),back_inserter(u));inter.swap(u);
    }
    int a=inter.empty()?bound:min(bound,inter[0]-1);
    if(a>best[k])best[k]=a,where[k]=s;
   }
   int r=s;while(r<t&&runner[r]<record[s])r++;
   rankgap=max(rankgap,r-s);
  }
  cout<<t<<" D "<<n<<" gap "<<rankgap;
  for(int k=1;k<=4;k++)cout<<" "<<best[k]<<"@"<<where[k];
  cout<<endl;
 }
}
