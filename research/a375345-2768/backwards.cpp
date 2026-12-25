#include <bits/stdc++.h>
using namespace std;
const int N=3000000;
vector<bool> composite(N+1);
int lowest=0, span=0,depth=0;
long long nodes=0,passed[6][5],counted[5];
struct State { int t,r,g; };
vector<State> trail;
double small=5;
int entry,mask;
void report(int t,int r,int h){
 cout<<"entry "<<entry<<" reduced "<<t<<"/"<<r<<" ratio "<<1.*t/r<<" depth "<<h<<" path";
 for(auto a:trail)cout<<" "<<a.r<<":"<<a.g;
 cout<<endl;
}
void visit(int t,int r,int h){
 for(;;){
  nodes++;
  if(t<2*r+1)return;
  if(t==2*r+1){cout<<"HIT "<<r+1<<endl;report(t,r,h);exit(1);}
  for(int j:{3,4})if(t<=j*r)mask|=(1<<j);
  if(r>200&&t*1./r<small){small=t*1./r;report(t,r,h);}
  if(h>depth)depth=h;
  span=max(span,r-entry/5);
  int k=r+1;
  int a=gcd(t+1,k);
  while(!(a&1))a/=2;
  auto take=[&](int d){
   int s=t+1-d;
   if(d>1&&s>=2*k+1&&gcd(s,k)==d){
    trail.push_back({s,k,d});visit(s,k,h+1);trail.pop_back();
   }
  };
  if(a>1){
   take(a);
   for(int d=3;1LL*d*d<=a;d+=2)if(a%d==0){take(d);if(a/d!=d)take(a/d);}
  }
  if(gcd(t,k)!=1)break;
  r=k;
 }
}
int main(){
 for(int i=3;i*i<=N;i+=2)if(!composite[i])for(int j=i*i;j<=N;j+=2*i)composite[j]=true;
 for(entry=9;entry<=N;entry+=2)if(composite[entry]){
  counted[entry%5]++;mask=0;visit(entry,entry/5,0);
  for(int j:{3,4})if(mask>>j&1)passed[j][entry%5]++;
 }
 cout<<"nodes "<<nodes<<" span "<<span<<" depth "<<depth<<endl;
 for(int j=0;j<5;j++)cout<<"residue "<<j<<" composite "<<counted[j]<<" four "<<passed[4][j]<<" three "<<passed[3][j]<<endl;
}
