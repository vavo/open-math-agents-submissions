#include <bits/stdc++.h>
using namespace std;
struct D {double v,u,w;};
using Law = array<D,180>;
struct Best {
 double score=-2, val=-1e99,p=0;vector<int> W;
 unsigned long long calls=0,bad=0;
 void test(const Law &z,int m,const vector<int>&xs,double t){
  ++calls;
  double raw=0,fi=0,mag=0;
  for(int i=0;i<m;i++){
   auto [a,b,c]=z[i]; if(a<=0)continue;
   double v=-c*log(a*m);
   raw+=v;mag+=abs(v);fi+=b*b/a;
  }
  double h=raw-fi;
  bad+=h>1.e-7;
  double r=h/(fi+mag+1.e-8);
  if(h>1.e-7)r=1+h;
  if(mag+fi>1.e-6&&r>score)score=r,val=h,p=t,W=xs;
 }
 void show(string tag,int m){
  ostringstream s;s<<setprecision(13)<<tag<<" m="<<m<<" calls="<<calls<<" pos="<<bad<<" ratio="<<score<<" Hpp="<<val<<" p="<<p<<" weights";
  for(int x:W)s<<" "<<x;
  #pragma omp critical
  cout<<s.str()<<endl;
 }
};
void shift(const Law &f, Law &z, int x,int m,double t){
 for(int i=0;i<m;i++){
  auto [a,b,c]=f[i];auto [r,s,h]=f[i<x?i+m-x:i-x];
  z[i]={a+t*(r-a),b+t*(s-b)+r-a,c+t*(h-c)+2*(s-b)};
 }
}
void step(Best& B,const Law&f,int m,vector<int>&xs,int left,double p){
 if(!left)return;
 Law z;
 for(int x=xs.empty()?1:xs.back();x<m;x++){
  shift(f,z,x,m,p);xs.push_back(x);
  if(xs.size()>1) B.test(z,m,xs,p);
  step(B,z,m,xs,left-1,p);
  xs.pop_back();
 }
}
int main(){
 const vector<double> ps={.5,.49,.45,.4,.35,.3,.2,.1,.04};
 #pragma omp parallel for num_threads(4) schedule(dynamic)
 for(int m=3;m<=16;m++){
  Best B;
  for(double p:ps){
   Law a{};a[0].v=1;
   vector<int> xs;
   step(B,a,m,xs,m<=11?12:10,p);
  }
  B.show("all",m);
 }
 #pragma omp parallel for num_threads(4) schedule(dynamic)
 for(int j=0;j<48;j++){
  int m=17+3*j;
  mt19937 rng(34567+m); Best B;
  for(int trial=0;trial<12500;trial++){
   double p=ps[rng()%ps.size()];
   int mode=rng()%4;
   vector<int>xs;Law a{},b;
   a[0].v=1;
   for(int i=0;i<36;i++){
    int x=1+rng()%(m-1);
    if(mode==1&&i>0&&rng()%2)x=xs[rng()%i];
    if(mode==2)x=1+rng()%7;
    if(mode==3&&i>0)x=(2*xs.back()+rng()%3+m-1)%m;
    if(x==0)x=1;
    xs.push_back(x);
    shift(a,b,x,m,p);
    if(i>1)B.test(b,m,xs,p);
    copy_n(b.begin(),m,a.begin());
   }
  }
  B.show("sample",m);
 }
}
