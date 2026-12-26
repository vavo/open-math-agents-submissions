#include <bits/stdc++.h>
using namespace std;
const int N=40000;
bool composite[N*2+5];
vector<int> primes;int below[2*N+5];
struct Report {int n,deep,origin,broken,defect,cut;long long steps;};
Report test(int n){
 vector<int> M(n+1),alive(n+1,1);
 int hi=n,k=n;
 while(k>1){
  int p=*prev(lower_bound(primes.begin(),primes.end(),2*k));
  assert(p>k);
  for(int i=p-k;i<=k;i++) M[i]=p-i;
  k=p-k-1;
 }
 int x=n,deep=0,origin=0,bad=0,defect=0,cut=0;
 long long cnt=0;
 for(int j=0;j<n;++j){
  assert(alive[x]);alive[x]=0;
  while(hi&&!alive[hi])hi--;
  int y=M[x],len=0,lim=x;
  M[x]=0;
  while(y){
   M[y]=0;
   int z=0;
   for(int p=below[lim+y];p>y;p=below[p]){
    int v=p-y;if(v<1)break;
    if(v!=y&&alive[v]&&M[v]<y){z=v;break;}
   }
   if(!z)break;
   int w=M[z];
   M[y]=z;M[z]=y;lim=z;y=w;len++;
  }
  if(len>deep)deep=len,origin=j;
  if(y!=((n-j-1)%2)){bad=j+1;defect=y;break;}
  if(!hi){assert(x==1);break;}
  int next=0;
  for(auto it=upper_bound(primes.begin(),primes.end(),hi+x);it!=primes.begin();){
   int v=*--it-x;if(v<1)break;
   if(alive[v]){next=v;break;}
  }
  if(!next){bad=-j-1;defect=x;break;}
  x=next;
  if(hi==x&&x==n-j-1&&!cut)cut=j+1;
  cnt+=len;
  if(hi==x&&x==n-j-1&&n>400)break;
 }
 return {n,deep,origin,bad,defect,cut,cnt};
}
int main(){
 for(int i=2;i<=N*2+2;i++)if(!composite[i]){
  primes.push_back(i);
  for(int j=i+i;j<=N*2+2;j+=i)composite[j]=true;
 }
 for(int i=2;i<=2*N+1;i++)below[i+1]=composite[i]?below[i]:i;
 vector<Report> rows(N+1);
 for(int lo=14002;lo<=N;lo+=2000){
  #pragma omp parallel for num_threads(6) schedule(dynamic,4)
  for(int n=lo;n<=min(N,lo+1999);n++)rows[n]=test(n);
  Report best{}; long long cnt=0;
  for(int n=lo;n<=min(N,lo+1999);n++){
   auto r=rows[n];if(r.broken){cout<<"BAD "<<n<<" "<<r.broken<<" "<<r.defect<<endl;return 0;}
   if(r.deep>best.deep)best=r;
   cnt+=r.steps;
  }
  cout<<"Through "<<min(N,lo+1999)<<" longest "<<best.deep<<" row "<<best.n<<" index "<<best.origin+1<<" changes "<<cnt<<endl;
 }
}
