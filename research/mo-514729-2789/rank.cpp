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
 for(int r=3;r<=7;r++){
  int m=(r==3?44:r==4?44:r==5?32:r==6?22:18);
  long long count=0,positive=0;
  V a(r),best;
  pair<double,int> top={-100,0};
  function<void(int,int)> go=[&](int i,int lo){
   if(i==r){
    int g=0;
    for(int t:a)g=gcd(g,t);
    if(g!=1)return;
    count++;
    V w;
    for(int t:a)w.push_back(a.back()-t),w.push_back(a.back()+t);
    auto q=eval(w);
    positive+=q.first>1e-7;
    if(q>top)top=q,best=a;
    return;
   }
   for(int t=lo;t<=m;t++)a[i]=t,go(i+1,t);
  };
  go(0,0);
  ostringstream o;o<<setprecision(16)<<"r="<<r<<" m="<<m<<" tested="<<count<<" positive="<<positive<<" score="<<top.first<<" k="<<top.second<<" weights";
  for(int x:best)o<<" "<<x;
  #pragma omp critical
  cout<<o.str()<<endl;
 }
}
