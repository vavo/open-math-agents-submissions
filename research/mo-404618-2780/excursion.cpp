#include <bits/stdc++.h>
using namespace std;
constexpr int R=4500,W=2*R+2,D=2500000;
static unsigned short g[W][W],run;
int dx[]={0,1,0,-1}, dy[]={1,0,-1,0};
struct Ant {
 int x,y,d;
 void turn(){
  auto &b=g[x+R][y+R];bool l=b==run;
  d=(d+(l?3:1))&3;b=l?0:run;
  x+=dx[d];y+=dy[d];
 }
 bool out(){return abs(x)>R||abs(y)>R;}
};
// Compress each direction stream into maximal periodic stretches (at least 100 steps).
void report(vector<Ant> &v){
 int m=v.size(),i=0;
 while(i+120<m){
  int p=2;
  for(;p<=128;p+=2){
   if(i+2*p>=m)break;
   int j=i+p;while(j<m&&v[j].d==v[j-p].d)j++;
   if(j-i<max(100,3*p))continue;
   cout<<" "<<i<<":"<<v[i].x<<","<<v[i].y<<"+"<<p<<"("<<v[i+p].x-v[i].x<<","<<v[i+p].y-v[i].y<<")*"<<(j-i)/p<<"TO"<<j<<":"<<v[j-1].x<<","<<v[j-1].y;
   i=j-1;break;
  }
  ++i;
 }
 cout<<endl;
}
int main(){
 for(int c:{8,13,17})for(int h=0;h<=68;h++){
  int x=111+2*c+46*h;
  ++run;Ant a{0,0,0},b{x,x+15,0};
  int q=52*x+10178,z=(q-11000)/92,V=2*z,t=q+12*z;
  for(int i=0;i<t;i++){a.turn();b.turn();}
  int n=0,out=0,H=-R,L=R;
  vector<Ant>A,B;
  bool show=h==18||h==42||h==68;
  for(;n<1000000;n++){
   if(show){A.push_back(a);B.push_back(b);}
   int u=a.x,v=a.y,s=b.x,r=b.y;
   H=max({H,a.x,b.x});L=min({L,a.x,b.x});
   a.turn();b.turn();
   if(a.x==s&&a.y==r&&b.x==u&&b.y==v){out=1;break;}
   if(a.out()||b.out()){out=-1;break;}
  }
  cout<<c<<" "<<x<<" "<<q%92<<" "<<V<<" "<<n<<" "<<out<<" "<<a.x<<" "<<a.y<<" "<<L<<" "<<H<<endl;
  if(show){cout<<"A";report(A);cout<<"B";report(B);}
 }
}
