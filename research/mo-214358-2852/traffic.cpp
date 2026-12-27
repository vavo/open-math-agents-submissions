#include <iostream>
#include <vector>
#include <map>
#include <algorithm>
using namespace std;
int main(int argc,char**argv){
 for(int j=1;j<argc;j++){
  int n=atoi(argv[j]);vector<vector<int>> row(n);vector<vector<int>> visits(n);
  long long edges=0,miss=0,dup=0,hit=0,shorts=0;double h=0,hb=0;
  map<int,int> periods;int run=0,longest=0;
  for(int x=n-1;x>=1;x--){
   for(int u=x+1;;u=row[u][x%row[u].size()]){
    row[x].push_back(u);
    if(u==n)break;
    visits[u].push_back(x);
   }
   int p=row[x].size();periods[p]++;edges+=p;h+=1./p;
   run=p<=12?0:run+1;longest=max(run,longest);
  }
  for(int u=1;u<n;u++){
   int p=row[u].size();vector<int> slots(p);
   for(int x:visits[u])slots[x%p]++;
   hit+=slots[p-1];hb+=double(visits[u].size())/p;
   for(int a:slots){miss+=a==0;dup+=max(a-1,0);}
   if(p<=12)shorts+=visits[u].size();
  }
  cout<<n<<" avg "<<double(edges)/n<<" harm "<<h/n<<" miss/n "<<double(miss)/n<<" end "<<double(hit)/n<<" pred "<<hb/n<<" shortvis "<<double(shorts)/n<<" run "<<longest;
  for(int p=1;p<=8;p++)cout<<" "<<periods[p];cout<<endl;
 }
}
