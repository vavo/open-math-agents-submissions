#include <bits/stdc++.h>
using namespace std;
using P=pair<int,int>;
using u64=uint64_t;
constexpr int T=32768;
vector<uint32_t> g((u64)(2*T+5)*(2*T+6)/2);
u64 idx(int x,int y){return u64(x)*(x+1)/2+y;}
struct Site{int x,y;array<uint16_t,10> r;};
int main(){
 vector<Site> a={{0,0,{}}},c;
 vector<P> b;
 g[0]=2;
 for(int t=1;t<=T;t++){
  b.clear();
  for(auto &z:a)for(int i=-2;i<=2;i++)if(i)for(int j:{abs(i)-3,3-abs(i)}){
   int u=abs(z.x+i),v=abs(z.y+j);
   if(u<v)swap(u,v);
   if(!v||u==v)continue;
   auto& s=g[idx(u,v)];
   if(!s){s=1;b.emplace_back(u,v);}
  }
  c.clear();
  for(auto [x,y]:b){
   int n=0;
   uint32_t p=0;
   for(int i=-2;i<=2;i++)if(i)for(int j:{abs(i)-3,3-abs(i)}){
    int u=abs(x+i),v=abs(y+j);
    if(u<v)swap(u,v);
    auto s=g[idx(u,v)];
    if(s>=2){++n;p=s-2;}
   }
   if(n==1){
    assert(p<a.size());
    c.push_back({x,y,a[p].r});
   }
  }
  a.swap(c);
  for(unsigned i=0;i<a.size();++i)g[idx(a[i].x,a[i].y)]=i+2;
  if(!(t&(t-1)))assert(a.size()==1&&a[0].x==2*t&&a[0].y==t);
  for(int k=0;k<10;k++){
   int q=32<<k,s=(t+q)%(2*q),m=(t-s)/q;
   if(m<1||s>q||(s!=0&&s!=2&&s!=8&&s!=16&&s!=q/4&&s!=q/2&&s!=q))continue;
   int r=0;P w{};
   for(auto&z:a){
    if(!s)z.r[k]=max(abs((z.x+q/2)%q-q/2),abs((z.y+q/2)%q-q/2));
    if(z.r[k]>r)r=z.r[k],w={z.x,z.y};
   }
   cout<<q<<" "<<m<<" "<<s<<" "<<a.size()<<" "<<r<<" "<<w.first<<" "<<w.second<<"\n";
  }
  if(!(t%1024))cout.flush();
 }
}
