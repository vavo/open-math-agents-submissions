#include <bits/stdc++.h>
using namespace std;
using P=pair<int,int>;
constexpr int T=32768;
using u64=uint64_t;
vector<unsigned char> g((u64)(2*T+5)*(2*T+6)/2);
u64 idx(int x,int y){return u64(x)*(x+1)/2+y;}
int main(){
 vector<P> a={{0,0}},b;
 map<int,set<P>> res;
 g[0]=3;
 for(int t=1;t<=T;t++){
  b.clear();
  for(auto [x,y]:a)for(int i=-2;i<=2;i++)if(i)for(int j:{abs(i)-3,3-abs(i)}){
   int u=abs(x+i),v=abs(y+j);
   if(u<v)swap(u,v);
   if(!v||u==v)continue;
   auto& s=g[idx(u,v)];
   if(s==0){s=1;b.emplace_back(u,v);}
  }
  a.clear();
  for(auto [x,y]:b){
   int n=0;
   for(int i=-2;i<=2;i++)if(i)for(int j:{abs(i)-3,3-abs(i)}){
    int u=abs(x+i),v=abs(y+j);
    if(u<v)swap(u,v);
    n+=g[idx(u,v)]==3;
   }
   if(n==1)a.emplace_back(x,y);
  }
  for(auto [x,y]:a)g[idx(x,y)]=3;
  if(t%32)continue;
  if(!(t&(t-1)))assert(a.size()==1&&a[0]==P(2*t,t));
  int q=t&-t,m=t/q;
  set<P> cells;
  int r=0;P witness{};
  for(auto [x,y]:a){
   int u=(x+q/2)/q,v=(y+q/2)/q;
   int d=max(abs(x-u*q),abs(y-v*q));
   if(d>r)r=d,witness={x,y};
   cells.emplace(u,v);
  }
  int gap=0,extra=0;
  if(q>=64){
   for(auto p:cells)gap+=!res[m].count(p);
   for(auto p:res[m])extra+=!cells.count(p);
  }
  res[m]=cells;
  cout<<q<<" "<<m<<" "<<a.size()<<" "<<cells.size()<<" "<<r<<" "<<witness.first<<" "<<witness.second<<" "<<gap<<" "<<extra<<"\n";
  if(!(t%1024))cout.flush();
 }
}
