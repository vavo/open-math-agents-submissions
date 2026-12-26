#include <algorithm>
#include <iostream>
#include <vector>
#include <set>
#include <array>
#include <numeric>
#include <cassert>
using namespace std;
using V=vector<int>;
constexpr int M=2048;
struct Edge {int d; V delta; V cost; V *before=nullptr;};
struct Orbit {V cells; vector<V> perm; vector<Edge> edge;};
int n,N,grid[170],W[200],sum0[200],C[200],D;
long long nodes,cap;
vector<Orbit> Q;
int score(){
 int s=0;
 for(int i=0;i<N;i++)for(int j=0;j<i;j++){
   int a=i/n-j/n,b=i%n-j%n;
   s+=gcd(grid[i],grid[j])*(a*a+b*b);
 }
 return s;
}
int baseline;
int proj(int i,int d){return 2*(d%2?i/n:i%n)-n+1;}
void search(int j,int slack){
 if(slack<=0||++nodes>cap)return;
 if(j==Q.size()){
   int z=score();assert(z>baseline);
   cout<<"BETTER "<<n<<" "<<z;for(int i=0;i<N;i++)cout<<" "<<grid[i];cout<<endl;exit(0);
 }
 auto &o=Q[j];
 V prev;for(int i:o.cells)prev.push_back(grid[i]);
 for(int r=0;r<o.perm.size();r++){
   int s=slack;
   for(auto &e:o.edge){
     s-=e.cost[M+C[e.d]+e.delta[r]]-(e.before?(*e.before)[M+C[e.d]]:0);
     if(s<=0)break;
   }
   if(s<=0)continue;
   for(auto &e:o.edge)C[e.d]+=e.delta[r];
   int k=0;for(int i:o.cells)grid[i]=o.perm[r][k++];
   search(j+1,s);
   for(auto &e:o.edge)C[e.d]-=e.delta[r];
   if(nodes>cap)break;
 }
 int k=0;for(int i:o.cells)grid[i]=prev[k++];
}
int main(int argc,char**argv){
 cap=atoll(argv[1]);
 while(cin>>n){
   N=n*n;D=2*(N/2)+2;Q.clear();nodes=0;
   for(int i=0;i<N;i++)cin>>grid[i];
   baseline=score();int slack=0;
   for(int d=4;d<D;d++){
     int m=d/2;W[d]=C[d]=sum0[d]=0;
     for(int i=1;i<m;i++)W[d]+=gcd(i,m)==1;
     for(int i=0;i<N;i++)if(grid[i]%m==0)sum0[d]+=proj(i,d);
     slack+=W[d]*sum0[d]*sum0[d];
   }
   for(int i=0;i<(n+1)/2;i++)for(int k=0;k<(n+1)/2;k++){
     set<int> p;for(int x:{i,n-1-i})for(int y:{k,n-1-k})p.insert(x*n+y);
     Orbit o;o.cells=V(p.begin(),p.end());V v;
     for(int j:p)v.push_back(grid[j]);
     sort(v.begin(),v.end());
     do{o.perm.push_back(v);}while(next_permutation(v.begin(),v.end()));
     for(int d=4;d<D;d++){
       Edge e;e.d=d;
       for(auto &a:o.perm){
         int z=0;
         for(int r=0;r<a.size();r++)if(a[r]%(d/2)==0)z+=proj(o.cells[r],d);
         e.delta.push_back(z);
       }
       if(*max_element(e.delta.begin(),e.delta.end()))o.edge.push_back(std::move(e));
     }
     if(o.edge.size())Q.push_back(std::move(o));
   }
   for(int j=0;j<Q.size();j++){
     int cnt[200]={};double best=-1;int k=j;
     for(int i=j;i<Q.size();i++)for(auto &e:Q[i].edge)cnt[e.d]++;
     for(int i=j;i<Q.size();i++){
       double s=0;
       for(auto &e:Q[i].edge){int m=*max_element(e.delta.begin(),e.delta.end()),t=cnt[e.d];s+=1.*W[e.d]*m*m/(t*t*t);}
       if(s>best){k=i;best=s;}
     }
     swap(Q[k],Q[j]);
   }
   vector<set<int>> reachable(D,{0});int root[200]={};
   for(int i=int(Q.size())-1;i>=0;i--){
     for(auto &e:Q[i].edge){
       int d=e.d;
       auto &a=reachable[d];
       e.cost.assign(2*M+1,0);
       for(int x=-M;x<=M;x++){
         int b=1000000000;
         auto p=a.lower_bound(-x);
         if(p!=a.end())b=min(b,W[d]*(x+*p)*(x+*p));
         if(p!=a.begin()){--p;b=min(b,W[d]*(x+*p)*(x+*p));}
         e.cost[x+M]=b;
       }
       set<int> z;
       for(int x:a)for(int v:e.delta)z.insert(x+v);
       a.swap(z);
       root[d]=1000000000;
       for(int y:a)root[d]=min(root[d],W[d]*y*y);
     }
   }
   for(int d=4;d<D;d++)slack-=root[d];
   V* last[200]={};
   for(auto &o:Q)for(auto &e:o.edge){
     e.before=last[e.d];last[e.d]=&e.cost;
     for(auto &z:e.cost)z-=root[e.d];
   }
   search(0,slack);
   cout<<n<<" "<<slack<<" "<<nodes<<" "<<(nodes>cap?"open":"exact")<<endl;
 }
}
