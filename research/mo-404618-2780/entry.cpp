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
 map<int,int> ks{
{-15,10178},{-13,9938},{-11,10498},{-9,9658},{-7,10290},{-5,11302},{-3,10086},{-1,10134},{1,9442},{3,9334},{5,9074},{7,9114},{9,8906},{11,8994},{13,9062},{15,8886},{17,8874},{19,9170},{21,13658},{23,12874},{25,18166},{29,11326},{31,12286},{33,10462},{35,18150},{41,8842},{45,8734},{47,8722},{49,8710},{51,8698},{53,8702},{55,8682},{57,8690},{59,12402},{61,9102},{63,9366},{65,9042},{67,11170},{69,12118},{73,9078},{75,8918}, };
 map<int,vector<int>> windows;
 vector<pair<int,int>> cases{{-15,10178}};
 for(auto p:ks)cases.push_back(p);
 int total=0,fail=0,walkfail=0;
 for(auto [d,k]:cases){
  int bad=0,last=0,worst=0,prior=total;
  for(int x:vector<int>{1001,89,135,181,227,501,2001}){
   for(int i=x;i<x+46;i+=2){
    ++run; Ant a{0,0,0},b{i,i-d,0}; int q=52*i+k,z=(q-11000)/92,v=2*z;
    int r=q%92; bool clean=true;
    for(int j=0;j<q+12*z;j++){
     if(j>=q&&(j-q)%12==0){
      int u=(j-q)/6;
      if(b.x+u!=-12||b.y+u!=9||b.d!=2)clean=false;
     }
     a.turn();b.turn();
    }
    vector<int> w{a.x+v,a.y+v,a.d,b.x+v,b.y+v,b.d};
    for(int y=-32;y<=10;y++)for(int h=-65;h<=-2;h++)
     if(g[h-v+R][y-v+R]==run)w.push_back((y+33)*64+h+65);
    if(!windows.count(r))windows[r]=w;
    if(!clean)walkfail++;
    if(windows[r]!=w){bad++;last=max(last,i);fail++;
      int diff=0;
      for(int a:w)diff+=find(windows[r].begin(),windows[r].end(),a)==windows[r].end();
      worst=max(worst,diff);
    }
    total++;
   }
  }
  cout<<d<<" "<<total-prior<<" "<<bad<<" "<<last<<" "<<worst<<endl;
 }
 cout<<"tested mismatch walkfail "<<total<<" "<<fail<<" "<<walkfail<<endl;
}
