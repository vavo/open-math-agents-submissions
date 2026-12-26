#include <bits/stdc++.h>
using namespace std;
constexpr int R=1200, A=3*R;
constexpr int tri(int a){return a*(a+1)/2;}
int owner[tri(A+R)+A+R+3],used[tri(A+R)+A+R+3];
int main(){
 int base=2,miss=0,triples=0,first=0,old=0,adj=0,longest=0,now=0;
 long long ages=0;
 int q[R+1]={},b[R+1]={},swaps=0, maxWait=0,pending=0,misswait=0;
 vector<int> pairs;
 for(int r=0;r<=R;r++){
  int s=0,k=1,lim=tri(A+R-r),cnt=0;
  if(r){
   int a=base;
   while(owner[a]||owner[a+1])a++;
   assert(a+4<=lim);
   for(int y=base;y<a;y++)if(!owner[y]){
    if(miss<58)cout<<y<<" ";
    miss++;
   }
   q[r]=a;
   int wait=0;
   for(int i=1;i<r;i++)wait+=b[i]>a;
   maxWait=max(maxWait,wait);
   pending+=wait>0;
   misswait+=(miss>old&&wait>0);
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
   s+=k;if(k==2)b[r]=s;owner[s]=r+1;used[k]=r+1;cnt++;
  }
  if(r==10||r==30||r==100||r==300||r==600||r==1200||r==R){
   cout<<"\nr "<<r<<" start "<<first<<" ratio "<<double(first)/(r*r)<<" missed "<<miss<<" triple "<<triples<<" free3 "<<adj<<" cleanMax "<<longest<<" totalAge "<<ages<<" lastRowCount "<<cnt<<endl;
  }
 }
 for(int r=1;r<=R;r++){
  assert(b[r]>=q[r]+3);
  if(r>1)assert(q[r]>=q[r-1]+4);
  for(int i=1;i<r;i++)if(b[i]>b[r]){
   assert(r==i+1&&b[r]==2*q[i]+3);
   if(swaps<8)cout<<"swap "<<i<<" "<<q[i]<<" "<<b[i]<<" "<<q[r]<<" "<<b[r]<<endl;
   swaps++;
  }
 }
 cout<<"swaps "<<swaps<<" maxWait "<<maxWait<<" pending "<<pending<<" misswait "<<misswait<<endl;
}
