#include <algorithm>
#include <iostream>
#include <vector>
#include <omp.h>
using namespace std;
int main(){
 for(int n=10;n<=100000;n*=10){
  vector<int> end(n),len(n),hole(n);
  vector<vector<unsigned long long>> marks(n,vector<unsigned long long>((n+63)/64));
  #pragma omp parallel for num_threads(8) schedule(dynamic,64)
  for(int s=0;s<n;s++){
   auto &bits=marks[s];
   auto used=[&](int x){return (bits[x/64]>>(x%64))&1;};
   int x=s;
   while(true){
    bits[x/64]|=1ULL<<(x%64);len[s]++;
    int y=-1;
    for(int h=n/10;h;h/=10)if(x/h%10&&!used(x-h)){y=x-h;break;}
    if(y<0)for(int h=1;h<n;h*=10)if(x/h%10!=9&&!used(x+h)){y=x+h;break;}
    if(y<0)break;
    x=y;
   }
   end[s]=x;
   while(hole[s]<n&&used(hole[s]))hole[s]++;
  }
  vector<int> seen(n,-1);
  int inc=0,proper=0,k=0,first=n,imin=n,best=n;
  for(int s=0;s<n;s++){
   if(len[s]<n){
    proper++;
    int x=end[s],j=0;
    while(j<(int)marks[x].size()&&!(marks[x][j]&~marks[s][j]))j++;
    if(j==(int)marks[x].size()){inc++;imin=min(imin,hole[s]);}
    int h=0;
    while(h<n&&((marks[x][h/64]|marks[s][h/64])>>(h%64)&1))h++;
    first=min(first,h);
   }
   int x=s;
   while(seen[x]<0){seen[x]=s;x=end[x];}
   if(seen[x]!=s)continue;
   vector<unsigned long long> u(marks[x].size());
   int l=0,b=x;
   do{
    for(int j=0;j<(int)u.size();j++)u[j]|=marks[x][j];
    x=end[x];l++;
   }while(x!=b);
   int h=0;while(h<n&&(u[h/64]>>(h%64)&1))h++;
   best=min(best,h);
   if(k++<10||h<n)cout<<"cycle "<<n<<" "<<b<<" length "<<l<<" min omitted "<<h<<endl;
  }
  cout<<"N "<<n<<" proper "<<proper<<" included "<<inc<<" min "<<imin<<" union "<<first<<" cycles "<<k<<" min "<<best<<endl;
 }
}
