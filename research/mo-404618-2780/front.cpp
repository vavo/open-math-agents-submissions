#include <bits/stdc++.h>
using namespace std;
constexpr int R=9200,W=2*R+2;
static unsigned char g[W][W],run;
int dx[]={0,1,0,-1}, dy[]={1,0,-1,0};
struct Ant{
 int x,y,d;
 void step(){
  auto &b=g[x+R][y+R];bool l=b==run;
  d=(d+(l?3:1))&3;b=l?0:run;
  x+=dx[d];y+=dy[d];
 }
};
int main(){
 for(int d=-15;d<=75;d+=2){
  ++run;Ant a{0,0,0},b{3001,3001-d,0};
  while(a.x>-9100&&abs(a.y)<R)a.step();
  for(int i=0;i<52*3001;i++)b.step();
  vector<Ant> seq;
  while(abs(b.x)<8400 && abs(b.y)<8400 && seq.size()<2000000){
   seq.push_back(b);b.step();
  }
  int e=seq.size(),p=1;
  while(p<e/3){
   int k=e-1;
   while(k>=p&&seq[k].d==seq[k-p].d)--k;
   if(k<e-max(1000,2*p)){
    k=k+1-p;int r=seq[k+p].x-seq[k].x,s=seq[k+p].y-seq[k].y;
    int l=R,h=-R,u=R,v=-R;
    for(int i=0;i<k+p;i++){
     l=min(l,seq[i].x);h=max(h,seq[i].x);
     u=min(u,seq[i].y);v=max(v,seq[i].y);
    }
    cout<<d<<" "<<k<<" "<<p<<" "<<r<<" "<<s<<" "<<seq[k].x<<" "<<seq[k].y<<" "<<l<<" "<<h<<" "<<u<<" "<<v<<" "<<e<<" "<<b.x<<" "<<b.y<<endl;
    break;
   }
   ++p;
  }
  if(p>=e/3)cout<<d<<" none "<<e<<" "<<b.x<<" "<<b.y<<endl;
 }
}
