#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using Mask=array<int,14>;
vector<array<int,3>> cross[196];
int main(){
 for(int i=0;i<14;i++)for(int j=0;j<14;j++)
 for(int x:{-1,1})for(int y:{-1,1})for(int d=1;d<14;d++){
  int a=i+d*x,b=j+d*y;
  if(min(a,b)<0||max(a,b)>=14)break;
  cross[i*14+j].push_back({i*14+b,a*14+j,a*14+b});
 }
 string l;
 set<Mask> seen;
 vector<Mask> q;
 int needed=0;
 while(cin>>l){
  Mask m{};
  for(int k=0;k<196;k++)if(l[k]=='1')m[k/14]|=1<<(k%14);
  if(!needed)needed=count(l.begin(),l.end(),'1');
  if(seen.insert(m).second)q.push_back(m);
 }
 long edges=0;
 for(size_t i=0;i<q.size();i++){
  if(q.size()>500000){cerr<<"capped\n";return 2;}
  auto S=q[i];
  auto bit=[&](int j){return (S[j/14]>>(j%14))&1;};
  for(int j=0;j<196;j++)if(!bit(j)){
   int c=0;
   array<int,3> f;
   for(auto p:cross[j])if(bit(p[0])&&bit(p[1])&&bit(p[2])){
    if(!c)f=p;
    else for(int &v:f)if(find(p.begin(),p.end(),v)==p.end())v=-1;
    ++c;
    if(f[0]<0 && f[1]<0 && f[2]<0)break;
   }
   if(c==0){
    cout<<"WIN ";
    for(int k=0;k<196;k++)cout<<(k==j||bit(k));
    cout<<"\n";return 0;
   }
   if(c){
    for(int t:f)if(t!=-1){
     Mask T=S;
     T[j/14]^=1<<(j%14);T[t/14]^=1<<(t%14);
     edges++;
     if(seen.insert(T).second)q.push_back(T);
    }
   }
  }
 }
 for(auto m:q){
  for(int v:m)for(int j=0;j<14;j++)cout<<((v>>j)&1);
  cout<<"\n";
 }
 cerr<<q.size()<<" vertices "<<edges/2<<" edges\n";
}
