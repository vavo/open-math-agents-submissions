#include <algorithm>
#include <iostream>
#include <vector>
#include <omp.h>
using namespace std;
int main(){
 for(int b=10;b<=100000;b*=10){
  vector<vector<int>> nb(b);
  for(int x=0;x<b;x++){
   for(int d=b/10;d;d/=10)if(x/d%10)nb[x].push_back(x-d);
   for(int d=1;d<b;d*=10)if(x/d%10<9)nb[x].push_back(x+d);
  }
  int sizes[10]{},worst[10],witness[10]{},stop[10]{};
  fill(worst,worst+10,b);
  #pragma omp parallel num_threads(10)
  {
   vector<unsigned char> h(b);
   #pragma omp for schedule(dynamic,64)
   for(int s=0;s<b;s++){
    fill(h.begin(),h.end(),0);
    int x=s,y=0,gap=0,peak=0;
    while(true){
     int z=h[x];h[x]=y+1;
     if(x==gap)while(gap<b&&h[gap])gap++;
     int nx=-1;
     for(int v:nb[x])if(h[v]<=z){nx=v;break;}
     if(nx>=0){x=nx;y=z;continue;}
     if(y==peak&&z==peak){
      #pragma omp critical
      {
       if(gap<b)sizes[peak]++;
       if(gap<worst[peak]){worst[peak]=gap;witness[peak]=s;}
      }
      peak++;y++;if(peak>=10||gap==b)break;
      continue;
     }
     if(z==y){y++;continue;}
     #pragma omp critical
     {
      stop[peak]++;
      for(int k=peak;k<=9;k++){
       if(gap<b)sizes[k]++;
       if(gap<worst[k]){worst[k]=gap;witness[k]=s;}
      }
     }
     break;
    }
   }
  }
  for(int k=0;k<10;k++)cout<<"B "<<b<<" levels "<<k+1<<" gap "<<worst[k]<<" start "<<witness[k]<<" incomplete "<<sizes[k]<<" trap "<<stop[k]<<endl;
 }
}
