#include <cassert>
#include <algorithm>
#include <iostream>
#include <vector>
using namespace std;
using L=long long;
int main(){
 constexpr int P=1009;
 constexpr L N=L(P)*P*P;
 vector<int> g(N/3+1);
 for(int i=2;i<=N/3;i++)if(!g[i])
  for(int j=i;j<=N/3;j+=i)g[j]=i;
 // 0=record even, 1=record odd, 2=below peak
 vector<unsigned char> state(N+1);
 cout<<"p total deep odd even worstLocalBias witnessX minDeepNum minDeepDen"<<endl;
 for(int p=32050;p>=3;p--)if(g[p]==p){
  int d=0,m=0,a=0;
  int cap=0,h[3]={},lo=0,den=0,when=0;
  L worst=-N;
  if(p<=P){
   int hi=min(N/p+1,L(p)*p*p);
   cap=p*p;
   while(hi>cap+1){
    int v=(hi+cap)/2;
    if((__int128)v*v*v*v*v<=(__int128)p*p*p*p*p*p*p*p*p*p*p*p)cap=v;
    else hi=v;
   }
  }
  struct Count{int c[3]={};};
  vector<Count> drop(cap/p+1);
  for(int t=1;t<=N/p;t++){
   L i=L(p)*t;
   int q=g[t];
   if(t<=cap){
    if(t%p==0&&t/p>p&&g[t/p]==t/p)
     for(int j=0;j<3;j++)h[j]-=drop[t/p].c[j];
    int total=h[0]+h[1]+h[2];
    if(t>=p*p&&total){
     if(!den||L(h[2])*den<L(lo)*total)lo=h[2],den=total;
     if(L(h[0]-h[1])*1000000/total>worst){
      worst=L(h[0]-h[1])*1000000/total;when=t;
     }
     if(t==p*p)cout<<p<<" "<<total<<" "<<h[2]<<" "<<h[1]<<" "<<h[0]<<" ";
    }
    if(q>p&&t/q<p&&p*(t/q)>q){
     int j=state[i];
     h[j]++;
     if(q<=cap/p)drop[q].c[j]++;
    }
   }
   if(q<=p){
    state[i]=d<m?2:((m-a)&1);
    if(t%p==0){if(d==m)a=d-1;}
    else{d++;m=max(m,d);}
   }else if(g[t/q]<=p){
    L u=L(t/q)*p;
    if(u<q?u%2==0:state[i]!=0)d--;
   }
  }
  if(p<=P)cout<<worst<<" "<<when<<" "<<lo<<" "<<den<<endl;
 }
}
