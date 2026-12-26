#include <iostream>
#include <vector>
#include <algorithm>
using namespace std;
int main(){
 const int n=1000000000;
 vector<bool> used(n);
 int x=0,b=10,count=0;
 while(true){
  used[x]=true;count++;
  int y=-1;
  for(int p=b/10;p;p/=10)
   if(x/p%10&&!used[x-p]){y=x-p;break;}
  if(y<0)for(int p=1;p<b;p*=10)
   if(x/p%10<9&&!used[x+p]){y=x+p;break;}
  if(y>=0){x=y;continue;}
  int holes=0,odd=0,front=0,t=b/10;
  while(front<b&&used[front])front++;
  for(int r=0;r<t;r++){
   bool gap=false;
   for(int q=0;q<10;q++){
    if(!used[q*t+r]){holes++;odd+=q%2;gap=true;}
    else if(gap)return 1;
   }
  }
  if(holes!=b-count||2*odd<holes||2*odd>holes+t)return 2;
  cout<<"B "<<b<<" count "<<count<<" terminal "<<x<<" frontier "<<front<<" old "<<holes<<" odd "<<odd<<endl;
  if(b==n)break;
  x+=b;b*=10;
 }
}
