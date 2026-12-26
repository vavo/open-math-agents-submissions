#include <bits/stdc++.h>
using namespace std;
int main(){
 vector<int> primes;
 for(int i=2;i<=4096;i++){
  bool ok=true;
  for(int d=2;d*d<=i;d++)if(!(i%d))ok=false;
  if(ok)primes.push_back(i);
 }
 mt19937 rng(880643);
 vector<char> used(2100);
 for(int t=0;t<200000;t++){
  int n=70+rng()%850;
  vector<int> sums;
  int u=0;
  while(5*primes[u]<6*29)sums.push_back(primes[u++]);
  while(sums.back()<=2*n){
   int p=sums.back(),k=u;
   while(5*primes[k]<6*p)k++;
   assert(k>u);
   int j=t%4?rng()%(k-u)+u:k-1;
   sums.push_back(primes[j]);u=j+1;
  }
  fill(used.begin(),used.end(),0);
  int v=n;used[n]=1;int high=n;
  for(int i=1;i<n;i++){
   while(used[high])high--;
   int w=0;
   for(auto it=upper_bound(sums.begin(),sums.end(),high+v);it!=sums.begin();){
    int y=*--it-v;
    if(y<=0)break;
    if(!used[y]){w=y;break;}
   }
   if(!w){
    cout<<"FAIL "<<n<<" "<<t<<" "<<v<<" "<<n-i<<endl;
    for(auto q:sums)cout<<q<<" ";
    cout<<endl;return 0;
   }
   used[w]=1;v=w;
  }
 }
 cout<<"No failures"<<endl;
}
