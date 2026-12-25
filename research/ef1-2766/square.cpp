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
const int M=7;
struct LP{
 int agent, row[128],col[M],m=0,n;
 Z v[128][M+1]={},den=1;
 LP(int N=0):n(N){iota(col,col+n,0);}
 bool add(int a,int b){
  for(int z=b;z;z&=z-1){
   int B=b^(z&-z); if((z&-z)<8)B|=1<<agent;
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
 int n;
 vector<P> pool;
 long long nodes=0,budget=4000000;
 bool lim=false;Z ans[3][M];
 bool go(LP *L[],int depth){
  if(++nodes>budget){lim=true;return false;}
  if(depth>=65)abort();
  Z w[3][M],sum[3][1<<M],trim[3][1<<M];
  for(int i=0;i<3;i++){
   L[i]->read(w[i]);sum[i][0]=trim[i][0]=0;
   for(int j=1;j<1<<n;j++){
     int k=j&(j-1);Z a=w[i][__builtin_ctz(j)];
     sum[i][j]=sum[i][k]+a;
     trim[i][j]=min(sum[i][k]+((j&7)?w[i][i]:0),trim[i][k]+a);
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

 void run(){
  n=7;
  P x{1,2,4};
  do{
   for(int h:{0,1}){
    int a=h?24:96,b=h?32:8;
    P y{a,b,b*2};
    sort(y.begin(),y.end());
    do{
     pool.push_back({x[0]|y[0],x[1]|y[1],x[2]|y[2]});
    }while(next_permutation(y.begin(),y.end()));
   }
  }while(next_permutation(x.begin(),x.end()));
  LP l[]={LP(n),LP(n),LP(n)};
  LP *L[]={l,l+1,l+2};
  for(int i=0;i<3;i++)l[i].agent=i;
  bool hit=go(L,0);
  cout<<"hit "<<hit<<" lim "<<lim<<" nodes "<<nodes<<endl;
  if(hit)for(int i=0;i<3;i++){
    for(int j=0;j<7;j++)cout<<ans[i][j]<<" ";
    cout<<endl;
  }
 }
};
int main(){Search s;s.run();}
