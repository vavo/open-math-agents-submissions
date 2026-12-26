#include <bits/stdc++.h>
using namespace std;
constexpr int B=3000000;
int c[B],h[B],b[B],first[B],secondT[B],third[B],src[B],src2[B];
int main(){
 vector<int> a{2};c[2]=1;
 long long pair1=0,pair2=0,trips=0,top=0;
 for(int t=0;t<=14000;t++){
  int N=a.size(),mx=0,above=0,hot=0;
  for(int u:a){
   int x=c[u];assert(x>0&&x<B);
   h[x]++;
   if(!first[x]) first[x]=t+1,src[x]=u;
   else if(!secondT[x]) secondT[x]=t+1,src2[x]=u;
   else if(!third[x]) third[x]=t+1;
   mx=max(mx,x);hot+=x>N;
  }
  int singles=0,gaps=0,thrice=0,young=0,maxDelay=0,cc=0;
  for(int y=N+1;y<=mx;y++){
   singles+=first[y]&&!secondT[y];gaps+=!first[y];thrice+=third[y]>0;young+=first[y]>t-10;
   if(first[y]&&!secondT[y])maxDelay=max(maxDelay,t+1-first[y]);
  }
  if(t==250||t==500||t%1000==0){
   cout<<"stage "<<t<<" N "<<N<<" leader "<<mx-N<<" hot "<<hot<<" holes "<<gaps<<" single "<<singles<<" third "<<thrice<<" maxwait "<<maxDelay<<" offsets";
   for(int i=1;i<=12;i++)cout<<" "<<c[i]-N;
   cout<<endl;
  }
  for(int i=0;i<N;i++){
   int y=c[a[i]];
   if(h[y] && !c[y]){a.push_back(y);b[y]=t+1;c[y]=-1;}
  }
  for(int y:a)c[y]=(c[y]<0?0:c[y]+1)+h[y],h[y]=0;
 }
}
