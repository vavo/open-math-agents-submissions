#include <cstdio>
#include <vector>
#include <cstdint>
#include <algorithm>
using namespace std;
int main(){
 const int bound=1500000000;
 vector<bool> composite(bound/2);
 for(int i=3;i*i<bound;i+=2)if(!composite[i/2])
   for(int j=i*i;j<bound;j+=i+i)composite[j/2]=1;
 vector<uint16_t> gaps;
 gaps.reserve(80000000);
 int p=3;
 for(int i=5;i<bound;i+=2)if(!composite[i/2]){
   if(i-p>=131070)return 3;
   gaps.push_back((i-p)/2);
   p=i;
 }
 printf("last prime %d, entries %zu\n",p,gaps.size());
 for(int power:{10000,100000,1000000,10000000,(int)gaps.size()}){
  vector<uint16_t> a(gaps.begin(),gaps.begin()+power),b(a.size()),stack(a.size());
  int n=a.size(),covered=1;
  for(int r=1;r<=80 && n>0;r++){
   int l=0,runs=0,stop=0;
   for(;stop<n && a[stop]<2;stop++){
    if(a[stop]==1 && (stop==0 || !a[stop-1])){l=stop+1;runs++;}
   }
   if(r>covered || stop==0 || !l){
    printf("uncertified row %d, prefix %d, entries %d\n",r,stop,n);break;
   }
   if(r+l>covered) {
    covered=r+l;
    if(power==(int)gaps.size())printf("r %d n %d binary %d runs %d L %d cert %d\n",r,n,stop,runs,l,covered);
   }
   if(stop==n)break;
   int k=0,limit=n;
   for(int i=n-1;i>=0;i--){
     auto x=a[i];
     while(k && stack[k-1]<x)--k;
     if(!k)limit=i;
     else b[i]=stack[k-1]-x;
     stack[k++]=x;
   }
   n=limit;swap(a,b);
  }
  printf("initial %d covers %d\n",power,covered);fflush(stdout);
 }
}
