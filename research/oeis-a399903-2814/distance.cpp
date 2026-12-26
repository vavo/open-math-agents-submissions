#include <bits/stdc++.h>
using namespace std;
constexpr int R=1200, A=3*R;
constexpr int tri(int a){return a*(a+1)/2;}
int owner[tri(A+R)+A+R+3],used[tri(A+R)+A+R+3];
int main(){
 int base=2,miss=0,triples=0,first=0,old=0,adj=0,longest=0,now=0;
 long long ages=0;
 map<int,pair<int,int>> cert;
 map<int,int> dist,lead;
 int fail=0,run=0,maxRun=0,maxD=0;
 int confirmed=0;
 for(int r=0;r<=R;r++){
  int s=0,k=1,lim=tri(A+R-r),cnt=0;
  if(r){
   int a=base;
   while(owner[a]||owner[a+1])a++;
   assert(a+4<=lim);
   for(int y=base;y<a;y++)if(!owner[y]){
    if(cert.count(y)){auto [at,d]=cert[y];lead[r-at]++;dist[d]++;confirmed++;}
    if(miss<58)cout<<y<<" ";
    miss++;
   }
   vector<int> free={0};
   vector<bool> dif(10000);
   int d=1;
   bool got=false;
   for(int x=a;x<=lim&&free.size()<=129;x++)if(!owner[x]){
    if(free.size()>1){
     int y=free.back();
     if(x-y>d&&y-free[free.size()-2]>d){
      if(!cert.count(y))cert[y]={r,d};
      got=true;
      if(d>maxD){maxD=d;cout<<endl<<"record r X d "<<r<<" "<<y<<" "<<d<<endl;}
     }
     for(int u:free)if(y-u<(int)dif.size())dif[y-u]=1;
     while(dif.at(d))d++;
    }
    free.push_back(x);
   }
   if(!got){fail++;maxRun=max(maxRun,++run);}else run=0;
   if(miss>old)now=0;else now++;
   old=miss;longest=max(longest,now);
   triples+=!owner[a+2];
   adj+=!owner[a+3];
   if(owner[a+2])ages+=r+1-owner[a+2];
   first=a;base=a+2;
  }
  while(s<lim){
   while(used[k]==r+1)k++;
   if(s+k>lim)break;
   if(owner[s+k]){
    int t=(s? k+1:first);
    while(t+s<=lim&&(used[t]==r+1||owner[s+t]||owner[s+t+k]))t++;
    if(s+t>lim)break;
    s+=t;owner[s]=r+1;used[t]=r+1;cnt++;
    if(s+k>lim)break;
   }
   s+=k;owner[s]=r+1;used[k]=r+1;cnt++;
  }
  if(r==10||r==30||r==100||r==300||r==600||r==1200||r==R){
   cout<<"\nr "<<r<<" start "<<first<<" ratio "<<double(first)/(r*r)<<" missed "<<miss<<" triple "<<triples<<" free3 "<<adj<<" cleanMax "<<longest<<" totalAge "<<ages<<" lastRowCount "<<cnt<<endl;
  }
 }
 cout<<"rows without certificate "<<fail<<" longest "<<maxRun<<" confirmed "<<confirmed<<endl;
 for(auto [d,v]:dist)cout<<d<<":"<<v<<" ";
 cout<<endl;
 for(auto [d,v]:lead)cout<<d<<":"<<v<<" ";
 cout<<endl;
 for(auto [x,z]:cert)assert(!owner[x]);
}
