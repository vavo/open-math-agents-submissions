#include <bits/stdc++.h>
using namespace std;
using P=pair<int,int>;
using Mask=vector<unsigned char>;
void check(int q,bool diag){
 const int r=q-(diag?2:1),span=6*q+1;
 const P ends[2]={{diag?q:2*q,diag?2*q:-q},{2*q,q}};
 const P right={diag?q:0,diag?-q:2*q};
 auto trans=[&](int x,int y){return diag?x-y:y;};
 auto normal=[&](int x,int y){return diag?x+y:x;};
 Mask M[3];
 auto run=[&](int a,int b,bool base){
  Mask H(size_t(span)*span);
  auto mark=[&](int x,int y)->unsigned char&{
   assert(abs(x-q)<=3*q&&abs(y-q)<=3*q);
   return H[size_t(x+2*q)*span+(y+2*q)];
  };
  auto patch=[&](P center,Mask& m,int op){
   if(op==0)m.resize(size_t(r+1)*(2*r+1));
   for(int lag=0;lag<=r;++lag)for(int j=-r;j<=r;++j){
    if(diag&&(j+lag)%2)continue;
    int x=center.first+(diag?(j-lag)/2:-lag),y=center.second+(diag?(-lag-j)/2:j);
    auto& v=m[size_t(lag)*(2*r+1)+j+r];
    auto& h=mark(x,y);
    if(!op)v=bool(h);
    if(op==1&&v)h=9;
    if(op==2)assert(v==bool(h));
   }
  };
  vector<P> B,N;
  if(a){B.emplace_back(0,0);if(!base)patch({0,0},M[a],1);}
  if(b){B.push_back(right);patch(right,M[b],1);}
  for(int t=1;t<=q;++t){
   N.clear();
   for(auto [x,y]:B)mark(x,y)=9;
   for(auto [x,y]:B)for(int i=-2;i<=2;i++)if(i)for(int j:{abs(i)-3,3-abs(i)}){
    if(normal(x+i,y+j)<(diag?3:2)*t-r)continue;
    auto& z=mark(x+i,y+j);
    if(!z)N.emplace_back(x+i,y+j);
    if(z!=9)++z;
   }
   B.clear();
   for(auto p:N){
    auto& z=mark(p.first,p.second);
    if(z==1)B.push_back(p);
    z=9;
   }
  }
  if(base){
   assert(set<P>(B.begin(),B.end())==set<P>(ends,ends+2));
   for(int i=0;i<2;++i)patch(ends[i],M[i+1],0);
   return;
  }
  int n=0;
  for(auto p:B)if(0<=trans(p.first,p.second)&&trans(p.first,p.second)<2*q){
   ++n;assert(p==ends[1]);
  }
  assert(n==(bool(a)!=bool(b)));
  if(n)patch(ends[1],M[a?2:1],2);
 };
 run(1,0,true);
 #pragma omp parallel for num_threads(4) schedule(dynamic)
 for(int i=0;i<9;i++)run(i/3,i%3,false);
 cout<<"OK "<<q<<" "<<(diag?"diag":"axis")<<" "<<r<<" 9 cases"<<endl;
}
int main(){
 for(int q=16;q<=8192;q*=2)for(bool d:{false,true})check(q,d);
}
