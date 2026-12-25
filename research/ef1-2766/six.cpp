#include<bits/stdc++.h>
using namespace std;
using Z=long long;
const int M=8;
struct LP{
 int row[128],col[M],m=0,n;
 Z v[128][M+1]={},den=1;
 LP(int N=0):n(N){iota(col,col+n,0);}
 bool add(int a,int b){
  for(int z=b;z;z&=z-1){
   int B=b^(z&-z);
   if(!B)return false;
   if(m>=125)abort();
   auto co=[&](int x){return ((B>>x)&1)-((a>>x)&1);};
   row[m]=n+m;
   for(int j=0;j<=n;j++){
    Z t=j==n?-den:(col[j]<n?den*co(col[j]):0);
    for(int i=0;i<m;i++)if(row[i]<n)t+=co(row[i])*v[i][j];
    v[m][j]=t;
   }
   m++;
  }
  for(int rep=0;rep<500;rep++){
   int p=-1,r=-1;
   for(int i=0;i<m;i++)if(v[i][n]<0&&(p<0||row[i]<row[p]))p=i;
   if(p<0)return true;
   for(int j=0;j<n;j++)if(v[p][j]>0&&(r<0||col[j]<col[r]))r=j;
   if(r<0)return false;
   Z k=v[p][r];assert(k<10000000&&den<10000000);
   for(int i=0;i<m;i++)if(i!=p)
    for(int j=0;j<=n;j++)if(j!=r){
     Z t=v[i][j]*k-v[i][r]*v[p][j];
     assert(t%den==0);v[i][j]=t/den;
    }
   v[p][r]=den;
   for(int j=0;j<=n;j++)if(j!=r)v[p][j]=-v[p][j];
   den=k;swap(row[p],col[r]);
  }
  abort();
 }
 void read(Z w[]){
  fill_n(w,n,0);
  for(int i=0;i<m;i++)if(row[i]<n)w[row[i]]=v[i][n];
 }
};
using P=array<int,3>;
struct Search{
 int n,edges[9]={};
 vector<P> pool;
 long long nodes=0,budget=600000;
 bool lim=false;Z ans[3][M];
 void enumP(int i,P b,int rest){
  if(i==n){
   for(int r=rest;r;r&=r-1)for(int s:b)if(!(edges[__builtin_ctz(r)]&s))return;
   pool.push_back(b);return;
  }
  for(int j=0;j<3;j++)if(!(b[j]&edges[i])){
   auto c=b;c[j]|=1<<i;enumP(i+1,c,rest);
  }
  enumP(i+1,b,rest|(1<<i));
 }
 bool go(LP *L[],int depth){
  if(++nodes>budget){lim=true;return false;}
  if(depth>=65)abort();
  Z w[3][M],sum[3][1<<M],trim[3][1<<M];
  for(int i=0;i<3;i++){
   L[i]->read(w[i]);sum[i][0]=trim[i][0]=0;
   for(int j=1;j<1<<n;j++){
     int k=j&(j-1);Z a=w[i][__builtin_ctz(j)];
     sum[i][j]=sum[i][k]+a;
     trim[i][j]=min(sum[i][k],trim[i][k]+a);
   }
  }
  vector<P> best;
  for(auto b:pool){
   bool ok=true;
   for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(trim[i][b[j]]>sum[i][b[i]])ok=false;
   if(!ok)continue;
   vector<P> next;
   for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(j!=i&&__builtin_popcount(b[j])>1){
     LP t=*L[i];
     if(t.add(b[i],b[j]))next.push_back({i,b[i],b[j]});
     if(!best.empty()&&next.size()>=best.size())goto skip;
   }
   if(next.empty())return false;
   best=move(next);
   if(best.size()==1)break;
   skip:;
  }
  if(best.empty()){memcpy(ans,w,sizeof w);return true;}
  for(auto [i,a,b]:best){
   LP t=*L[i];assert(t.add(a,b));
   auto prev=L[i];L[i]=&t;
   if(go(L,depth+1))return true;
   L[i]=prev;
   if(lim)return false;
  }
  return false;
 }
 int test(int N,int e){
  n=N;int p=0;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++)if(e>>(p++)&1)edges[i]|=1<<j,edges[j]|=1<<i;
  for(int i=0;i<n;i++)if(!edges[i]||__builtin_popcount(edges[i])==n-1)return 3;
  enumP(0,{},0);
  LP x(n); LP *L[]={&x,&x,&x};
  if(!go(L,0))return lim?1:0;
  stringstream s;s<<"HIT "<<n<<" "<<e<<" ";
  for(int i=0;i<3;i++){s<<" /";for(int j=0;j<n;j++)s<<" "<<ans[i][j];}
#pragma omp critical
  cout<<s.str()<<endl;
  return 2;
 }
};
int main(){
 for(int n:{6}){
 int r=n*(n-1)/2; vector<int> a,seen(1<<r);
 int mask[8][8]={},h=0;
 for(int j=1;j<n;j++)for(int i=0;i<j;i++)mask[i][j]=mask[j][i]=1<<h++;
 for(int e=0;e<(1<<r);e++)if(!seen[e]){
  a.push_back(e);int P[8];iota(P,P+n,0);
  do{
   int b=0;
   for(int j=1;j<n;j++)for(int i=0;i<j;i++)if(mask[i][j]&e)b|=mask[P[i]][P[j]];
   seen[b]=1;
  }while(next_permutation(P,P+n));
 }
 cout<<"start "<<n<<" "<<a.size()<<endl;
 long long cnt=0,worst=0,lim=0,bad=0,reduced=0;
#pragma omp parallel for schedule(dynamic) num_threads(6) reduction(+:cnt,lim,bad,reduced) reduction(max:worst)
 for(int i=0;i<(int)a.size();i++){
  Search t;int v=t.test(n,a[i]);lim+=v==1;bad+=v==2;reduced+=v==3;cnt+=t.nodes;worst=max(worst,t.nodes);
  if(v==1){
#pragma omp critical
   cout<<"limit "<<n<<" "<<a[i]<<" "<<t.pool.size()<<endl;
  }
 }
 cout<<"finish "<<n<<" "<<cnt<<" "<<worst<<" reduced "<<reduced<<" limited "<<lim<<" hit "<<bad<<endl;
 }
}
