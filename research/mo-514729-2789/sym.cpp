#include <bits/stdc++.h>
using namespace std;
using V=vector<int>;
using U=unsigned long long;
pair<double,int> eval(const V&w) {
 int n=w.size(),h=n/2+1,s=accumulate(w.begin(),w.end(),0);
 if(s==0)return {-100,0};
 int m=s+1;
 vector<U> d((h+1)*m);
 d[0]=1;
 int z=0,j=0;
 for(int a:w){
  for(int k=min(j,h-1);k>=0;k--){
   auto l=d.data()+k*m;
   auto r=l+m+a;
   for(int x=0;x<=z;x++)r[x]+=l[x];
  }
  z+=a;j++;
 }
 double H[64]={};
 for(int k=1;k<=h;k++){
  U tot=0;double a=0;
  for(int i=k*m;i<(k+1)*m;i++){
   auto c=d[i];tot+=c;if(c>1)a+=c*log(double(c));
  }
  H[k]=log(double(tot))-a/tot;
 }
 pair<double,int> best={-100,0};
 for(int k=1;k<h;k++)
  best=max(best,{double(k*(n-k))*(H[k-1]+H[k+1]-2*H[k]),k});
 return best;
}
int main(){
 #pragma omp parallel for num_threads(4) schedule(dynamic)
 for(int job=0;job<36;job++){
  int n=6+2*(job%9);
  mt19937 gen(61727+job);int nbad=0;
  pair<double,int> best={-100,0}; V good;int m=5+10*(job/9);
  for(int j=0;j<200;j++){
   V w(n);
   for(int i=0;i<n/2;i++)w[i]=gen()%(m+1),w[i+n/2]=2*m-w[i];
   double r=eval(w).first;
   for(int i=0;i<160;i++){
    V v=w;
    int t=gen()%(n/2);
    switch(gen()%4){
     case 0:v[t]=gen()%(m+1);break;
     case 1:v[t]=v[gen()%(n/2)];break;
     case 2:v[t]=min(m,max(0,v[t]+int(gen()%9)-4));break;
     default:v[t]=(v[gen()%(n/2)]+v[gen()%(n/2)])/2;break;
    }
    v[t+n/2]=2*m-v[t];
    if(all_of(v.begin(),v.end(),[&](int a){return v[0]==a;}))continue;
    auto p=eval(v);
    if(p>best)good=v,best=p;
    if(p.first>1e-7)nbad++;
    if(p.first>=r||p.first>r-double(gen()%1000)/500*(1-i/160.))w=v,r=p.first;
   }
  }
  ostringstream s;
  s<<setprecision(11)<<best.first<<" n="<<n<<" k="<<best.second<<" positive="<<nbad<<" weights";
  sort(good.begin(),good.end());
  for(int x:good)s<<" "<<x;
  #pragma omp critical
  cout<<s.str()<<endl;
 }
}
