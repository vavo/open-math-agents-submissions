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
int main(){
 const int d=-15,k=10178;
 for(int x=1001;x<=1045;x+=2){
  ++run;Ant a{0,0,0},b{x,x-d,0};
  int q=52*x+k,Z=(q-11000)/92,V=2*Z;
  int t=q+12*Z;
  for(int i=0;i<t;i++){a.turn();b.turn();}
  cout<<q%92<<" "<<x<<" "<<a.x+V<<" "<<a.y+V<<" "<<b.x+V<<" "<<b.y+V<<" ";
  int n=0,h=-R,l=R,lo=0,hi=0;string e;
  for(;n<500000;n++){
   int u=a.x,v=a.y,s=b.x,z=b.y;
   h=max({h,u+V,s+V});l=min({l,u+V,s+V});lo=min({lo,v+V,z+V});hi=max({hi,v+V,z+V});
   a.turn();b.turn();
   if(a.x==s&&a.y==z&&b.x==u&&b.y==v){e="ex";break;}
   if(h>600||hi>600||l< -600||lo< -600){e="far";break;}
  }
  cout<<n<<" "<<e<<" "<<l<<" "<<h<<" "<<lo<<" "<<hi<<" "<<a.x+V<<" "<<a.y+V<<" "<<b.x+V<<" "<<b.y+V<<endl;
 }
 return 0;
}
