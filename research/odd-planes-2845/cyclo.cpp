#include <bits/stdc++.h>
using namespace std;
using R=vector<int>;
using M=vector<R>;
int Q,P;
R lg,ex;
int slow(int x,int y){
 int z=0;
 while(y){
  if(y&1) z^=x;
  y>>=1;x*=2;if(x>=Q)x^=P;
 }
 return z;
}
int mul(int x,int y){return x&&y?ex[lg[x]+lg[y]]:0;}
int inv(int x){assert(x);return ex[Q-1-lg[x]];}
void field(int f,int p,int z,int n){
 Q=1<<f;P=p;
 ex.resize(2*Q);lg.resize(Q);
 for(int g=2;g<Q;g++){
  int a=1,k=0;
  do{
   lg[a]=k;ex[k]=ex[k+Q-1]=a;k++;a=slow(a,g);
  }while(a!=1 && k<Q-1);
  if(k==Q-1){assert(a==1);break;}
  assert(g+1<Q);
 }
 int a=1;
 for(int i=0;i<n;i++){assert(i==0||a!=1);a=mul(a,z);}
 assert(a==1);
}
void add(R& a,const R& b,int c){
 if(c)for(int i=0;i<(int)a.size();i++)a[i]^=mul(b[i],c);
}
int pivot(const R& a){return find_if(a.begin(),a.end(),[](int x){return x;})-a.begin();}
void reduce(R &a,const M &m){
 for(auto &b:m){int j=pivot(b);add(a,b,a[j]);}
}
void extend(M &m,R a){
 int j=pivot(a);if(j==(int)a.size())return;
 int t=inv(a[j]);for(int& x:a)x=mul(x,t);
 for(R& b:m)add(b,a,b[j]);
 m.insert(lower_bound(m.begin(),m.end(),j,[](const R& b,int i){return pivot(b)<i;}),a);
}
vector<M> classes;
int dim;
long long nodes;
double endtime;
M survivor;
bool visit(const M& m){
 if((++nodes%128)==0 && double(clock())/CLOCKS_PER_SEC>endtime)throw 1;
 if(m.size()==dim)return false;
 M best;
 for(auto &E:classes){
  set<R> odd;
  for(R a:E){
   reduce(a,m);
   if(!odd.erase(a))odd.insert(a);
  }
  if(odd.empty())continue;
  if(best.empty()||odd.size()<best.size())best.assign(odd.begin(),odd.end());
  if(best.size()==2)break;
 }
 if(best.empty()){survivor=m;return true;}
 if(m.size()+1==dim)return false;
 set<R> seen;
 for(int i=1;i<(int)best.size();i++){
  R a=best[i];add(a,best[0],1);
  int t=inv(a[pivot(a)]);for(int& x:a)x=mul(t,x);
  if(!seen.insert(a).second)continue;
  M b=m;extend(b,a);
  if(visit(b))return true;
 }
 return false;
}
void solve(int n,int k,int f,int p,int z,int sec){
 field(f,p,z,n);
 R s,v;
 for(int i=0,a=1;i<n;i++,a=mul(a,z))if(i%(n/k))s.push_back(i),v.push_back(a);
 dim=s.size()-3;classes.assign(n,{});
 for(int i=0;i<s.size();i++)for(int j=0;j<i;j++){
  R r(dim);int t=inv(v[i]^v[j]);
  if(i>=3)r[i-3]=t;if(j>=3)r[j-3]=t;
  classes[(s[i]+s[j])%n].push_back(r);
 }
 M m;
 for(auto &E:classes){
  assert(E.size()%2==0);
  R a(dim);for(auto &r:E)add(a,r,1);reduce(a,m);extend(m,a);
 }
 cout<<n<<" minus "<<k<<" free "<<dim-m.size()<<flush;
 nodes=0;endtime=double(clock())/CLOCKS_PER_SEC+sec;
 try{
  if(visit(m)){
   R x(dim);int j=0;for(auto& r:survivor)if(pivot(r)==j)j++;
   x[j]=1;for(auto& r:survivor)x[pivot(r)]=r[j];
   cout<<" residue";
   for(int a:x)cout<<" "<<a;
  }else cout<<" excluded";
 }catch(int){cout<<" incomplete";}
 cout<<" nodes "<<nodes<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
int main(){
 solve(15,3,4,19,2,3);
 solve(27,3,18,262153,66562,6);
 solve(39,3,12,4129,134,10);
 solve(51,3,8,283,32,10);
 solve(35,7,12,4119,3288,25);
 solve(55,11,20,1048585,217676,82);
}
