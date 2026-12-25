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
 ++run; Ant t{0,0,0};vector<int> word;
 for(int i=0;i<14000;++i){t.turn();word.push_back(t.d);}
 int cut=word.size()-104;
 while(cut>0&&word[cut-1]==word[cut+103])cut--;
 cerr<<"solo "<<cut<<" "<<t.x<<" "<<t.y<<endl;
 for(int d=-15;d<=75;d+=2)for(int x:{101,103,105,201,203,205,401,403,405,801,803,805,1601,1603,1605}){
  ++run;Ant a{0,0,0},b{x,x-d,0};int t1=-1,t2=-1,ex=0,l=0,h=0,c=0;
  int x1=0,y1=0,x2=0,y2=0;
  for(int i=0;i<D;++i){
   int ox=a.x,oy=a.y,ux=b.x,uy=b.y;
   a.turn();b.turn();c=i+1;
   int w=word[i<cut?i:cut+(i-cut)%104];
   if(t1<0&&a.d!=w)t1=c,x1=ox,y1=oy;
   if(t2<0&&b.d!=w)t2=c,x2=ux,y2=uy;
   if(t2>=0)l=min(l,b.x),h=max(h,b.x);
   if(a.x==ux&&a.y==uy&&b.x==ox&&b.y==oy){ex=1;break;}
   if(a.out()||b.out()){ex=-1;break;}
  }
  cout<<d<<" "<<x<<" "<<t1<<" "<<t2<<" "<<ex<<" "<<c<<" "<<x1<<" "<<y1<<" "<<x2<<" "<<y2<<" "<<l<<" "<<h<<" "<<a.x<<" "<<b.x<<endl;
 }
}
