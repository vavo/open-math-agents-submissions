#include <bits/stdc++.h>
using namespace std;
using V=vector<int>;
struct Jet {double x,d,h;};
double score(const V&W,double p){
 Jet a[2048]{},b[2048];Jet *f=a,*g=b;
 f[0].x=1;
 int L=0;
 for(int w:W){
  int v=abs(w),s=w<0?-1:1;
  double t=s==1?p:1-p;
  for(int i=0;i<=L+v;i++){
   auto u=i<=L?f[i]:Jet{};
   auto r=i>=v?f[i-v]:Jet{};
   g[i]={u.x+t*(r.x-u.x),u.d+t*(r.d-u.d)+s*(r.x-u.x),u.h+t*(r.h-u.h)+2*s*(r.d-u.d)};
  }
  L+=v;swap(f,g);
 }
 double H=0;
 for(int i=0;i<=L;i++){
  auto [x,d,h]=f[i];
  if(x>0)H-=h*log(x)+d*d/x;
 }
 return H;
}
int main(){
 #pragma omp parallel for num_threads(4) schedule(dynamic)
 for(int j=0;j<72;j++){
  mt19937 rng(67473+j);
  int n=5+(j%12)*3;
  int M=j%3==0?9:36;
  double p=vector<double>{.5,.46,.4,.3,.2,.1}[j/12];
  V best;
  double top=-1e9;
  int pos=0;
  for(int it=0;it<140;it++){
   V v(n);
   for(int i=0;i<n;i++){
    int x=1+rng()%M;
    if(it%4==0)x=1+rng()%3;
    if(it%4==1&&i>1&&rng()%2)x=abs(v[rng()%i]);
    if(it%4==2)x=1<<int(rng()%5);
    v[i]=(rng()%2)?x:-x;
   }
   double cur=score(v,p);
   for(int r=0;r<170;r++){
    V t=v;
    int idx=rng()%n;
    switch(rng()%6){
    case 0:t[idx]*=-1;break;
    case 1:t[idx]=v[rng()%n];break;
    case 2:t[idx]=(rng()%2?1:-1)*(1+int(rng()%M));break;
    case 3:t[idx]=v[rng()%n]+v[rng()%n];break;
    case 4:t[idx]+=rng()%2?1:-1;break;
    default: for(int i=0;i<3;i++)t[rng()%n]*=-1;
    }
    if(!t[idx]||abs(t[idx])>40)continue;
    double z=score(t,p);
    if(z>top)top=z,best=t;
    if(z>1e-7)pos++;
    if(z>=cur||z>cur-log(1+(rng()%2000)*.001)*2*(1-r/170.))v=t,cur=z;
   }
  }
  ostringstream s;s<<setprecision(15)<<top<<" p="<<p<<" n="<<n<<" pos="<<pos<<" w";
  for(int w:best)s<<" "<<w;
  #pragma omp critical
  cout<<s.str()<<endl;
 }
}
