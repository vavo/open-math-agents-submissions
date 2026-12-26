#include <array>
#include <cstdio>
#include <vector>
using namespace std;
constexpr int k=4;
struct Point { int x=-1,y=0; };
int p,B,C,inv[3000];
bool sq[3000],pass[3000];
Point add(Point a,Point b){
 if(a.x<0)return b;
 if(b.x<0)return a;
 int m;
 if(a.x==b.x){
  if(a.y!=b.y||!a.y)return {};
  m=((3*a.x+2*B)*a.x+C)%p*inv[2*a.y%p]%p;
 }else m=(a.y-b.y+p)*inv[(a.x-b.x+p)%p]%p;
 int x=(m*m-B-a.x-b.x+3*p)%p;
 return {x,(m*(a.x-x+p)-a.y+p)%p};
}
using Vec=array<int,5>;
Point mults[5][2*k+1];
vector<Vec> keep;
void walk(int i,bool nz,Point q,Vec& v){
 if(i==5){
  if(nz && (q.x<0||pass[q.x]))keep.push_back(v);
  return;
 }
 for(int l=nz?-k:0;l<=k;l++){
  v[i]=l;
  walk(i+1,nz||l,add(q,mults[i][l+k]),v);
 }
}
int main(){
 int i,j,h=0,d[4];long long total=0;
 while(scanf("%d%d%d",&i,&j,&p)==3){
  for(int &x:d)scanf("%d",&x);
  int A=d[0]*d[1]%p*d[2]%p;
  B=(d[0]*d[1]+d[1]*d[2]+d[2]*d[0])%p;
  C=(d[0]+d[1]+d[2])*A%p;
  inv[1]=1;
  for(int r=2;r<p;r++)inv[r]=p-p/r*inv[p%r]%p;
  for(int r=0;r<p;r++)sq[r]=false;
  for(int r=0;r<p;r++)sq[r*r%p]=true;
  for(int r=0;r<p;r++){
   bool ok=sq[r];
   for(int t=0;t<3;t++)ok=ok&&sq[(1+d[t]*r)%p];
   pass[A*r%p]=ok;
  }
  for(auto &ms:mults){
   int x=0,y=1;
   if(&ms!=&mults[0])scanf("%d%d",&x,&y);
   Point g={x*A%p,y*A%p};
   for(int l=1;l<=k;l++){
    Point a=ms[k+l]=add(ms[k+l-1],g);
    ms[k-l]={a.x,(p-a.y)%p};
   }
  }
  if(!h){
   keep.clear();Vec v;walk(0,false,{},v);
  }else{
   int z=0;
   for(auto v:keep){
    Point q;
    for(int r=0;r<5;r++)q=add(q,mults[r][k+v[r]]);
    if(q.x<0||pass[q.x])keep[z++]=v;
   }
   keep.resize(z);
  }
  if(++h==32){
   h=0;total+=keep.size();
   for(auto v:keep){
    int sum=0;for(int x:v)sum+=x*x;
    if(sum==1)continue;
    printf("%d %d",i,j);
    for(int x:v)printf(" %d",x);
    puts("");
   }
  }
 }
 fprintf(stderr,"%lld survivors\n",total);
}
