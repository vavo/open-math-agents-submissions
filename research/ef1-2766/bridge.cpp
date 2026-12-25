#include<iostream>
#include<algorithm>
#include<vector>
#include<cassert>
#include<cstring>
#include<numeric>
#include<array>
#include<sstream>
using namespace std;
using Z=long long;
const int M=9;
struct LP{
 int pack=0;int row[128],col[M],m=0,n;
 Z v[128][M+1]={},den=1;
 LP(int N=0):n(N){iota(col,col+n,0);}
 bool add(int a,int b){
  for(int z=b;z;z&=z-1){
   int B=b^(z&-z);
   if(!B&&!(pack&b))return false;
   if(m>=125)abort();
   auto co=[&](int x){return (((B>>x)&1)-((a>>x)&1))*(1+((pack>>x)&1))+(((b^B)&pack)>>x&1);};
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
 long long nodes=0,budget=1000000;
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
     Z extra=L[i]->pack&(j^k)?a:0;sum[i][j]=sum[i][k]+a+extra;
     trim[i][j]=extra+min(sum[i][k],trim[i][k]+a);
   }
  }
  vector<P> best;
  for(auto b:pool){
   bool ok=true;
   for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(trim[i][b[j]]>sum[i][b[i]])ok=false;
   if(!ok)continue;
   vector<P> next;
   for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(j!=i&&(__builtin_popcount(b[j])>1||(b[j]&L[i]->pack))){
     LP t=*L[i];
     if(t.add(b[i],b[j]))next.push_back({i,b[i],b[j]});
     if(!best.empty()&&next.size()>=best.size())goto skip;
   }
   if(next.empty())return false;
   best=std::move(next);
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
 int test(int N,long long e,int pack,int mask){
  n=N;int idx=0;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++)if(e>>(idx++)&1)edges[i]|=1<<j,edges[j]|=1<<i;
  enumP(0,{},0);
  stable_sort(pool.begin(),pool.end(),[](P a,P b){auto score=[](P c){
   int x=0;for(int u:c)x+=__builtin_popcount(u)>1;return x;};return score(a)<score(b);});
  LP x(n); x.pack=pack;
  for(int i=0;i<n;i++)if(pack>>i&1){
    int m=x.m++;x.row[m]=n+m;x.v[m][i]=-2;x.v[m][n-1]=1;
  }
  LP p[3]={x,x,x};
  for(int i=0;i<n;i++)if(pack>>i&1)for(int j=0;j<3;j++){
    int m=p[j].m++;p[j].row[m]=n+m;
    p[j].v[m][i]=-2;p[j].v[m][i+1+(mask>>(i+j)&1)]=1;
  }
  LP *L[]={p,p+1,p+2};
  if(!go(L,0))return lim?1:0;
  stringstream s;s<<"HIT "<<n<<" "<<e<<" ";
  for(int i=0;i<3;i++){s<<" /";for(int j=0;j<n;j++)s<<" "<<ans[i][j];}

  cout<<s.str()<<endl;
  return 2;
 } void side(int k){
  n=5;edges[0]=edges[1]=16;edges[4]=3;
  enumP(0,{},0);
  pool.erase(remove_if(pool.begin(),pool.end(),[](auto a){return !(a[0]&15)||!(a[1]&15)||!(a[2]&15);}),pool.end());
  LP p(n),q(n);
  for(int h=k?2:4;h<=(k?3:4);h++){
    int m=p.m++;p.row[m]=n+m;p.v[m][0]=p.v[m][1]=1;p.v[m][h]=-1;
  }
  LP *L[]={&p,&q,&q};
  bool hit=go(L,0);assert(!hit&&!lim);
  cout<<k<<" "<<pool.size()<<" "<<nodes<<" hit "<<hit<<" lim "<<lim<<endl;
 }
};

int main(){
 for(int k:{0,1}){Search s;s.side(k);}
 for(int a=2;a<=4;a++)for(int b=a;b<=4;b++)if(a+b>=6)
 for(int c=a-2;c<=2;c++)for(int d=b-2;d<=2;d++){
  if(a==b&&d<c)continue;
  // Compress each side of size four to three vertices.
  int A=min(a,3),B=min(b,3),C=c-(a==4),D=d-(b==4),n=A+B+1;
  int packed=(a==4?1:0)|(b==4?1<<A:0);
  long long e=0;int t=0;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++){
    bool edge=j<n-1?(i<A&&j>=A):(i<C||(i>=A&&i<A+D));
    if(edge)e|=1LL<<t;
    t++;
  }
  int cases=0;long long count=0;
  // For each pair, agent zero's larger compatible good is the first by symmetry.
  for(int m=0;m<64;m++)if(!(m&packed)&&!(m&~(packed*7))){
    Search s;int v=s.test(n,e,packed,m);assert(v==0);
    cases++;count+=s.nodes;
  }
  cout<<a<<" "<<b<<" "<<c<<" "<<d<<" cases "<<cases<<" nodes "<<count<<endl;
 }
}
