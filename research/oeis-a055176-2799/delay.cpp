#include <bits/stdc++.h>
using namespace std;
constexpr int B=3000000;
int c[B],h[B],b[B],first[B],secondT[B],third[B],src[B],src2[B];
int main(){
 vector<int> a{2};c[2]=1;
 long long pair1=0,pair2=0,trips=0,top=0;
 for(int t=0;t<=25000;t++){
  int N=a.size(),mx=0,above=0,hot=0;
  for(int u:a){
   int x=c[u];assert(x>0&&x<B);
   h[x]++;
   if(!first[x]) first[x]=t+1,src[x]=u;
   else if(!secondT[x]) secondT[x]=t+1,src2[x]=u;
   else if(!third[x]) third[x]=t+1;
   mx=max(mx,x);hot+=x>N;
  }
  if(t==500||t%1000==0) {
   int wait[6]={},arg[6]={},sz[6]={};
   for(int i=0;i<N;i++){
    int y=a[i];if(y==2||!secondT[y]||third[y])continue;
    int d=secondT[y]-first[y],j=min(d,5);
    sz[j]++;
    if(t+1-first[y]>wait[j])wait[j]=t+1-first[y],arg[j]=y;
   }
   cout<<"stage "<<t<<" N "<<N<<" max age by lag";
   for(int j=0;j<6;j++)cout<<" "<<sz[j]<<"/"<<wait[j]<<"/"<<arg[j];
   cout<<endl;
  }
  for(int i=0;i<N;i++){
   int y=c[a[i]];
   if(h[y] && !c[y]){a.push_back(y);b[y]=t+1;c[y]=-1;}
  }
  for(int y:a)c[y]=(c[y]<0?0:c[y]+1)+h[y],h[y]=0;
 }
}
