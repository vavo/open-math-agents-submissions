#define LIB
#include "quotient.cpp"
#include <map>
#include <numeric>
#include <set>
using V=array<int,3>;
int id;
V col(int j){return {base[id][0][j]-48,base[id][1][j]-48,base[id][2][j]-48};}
V mul(V a,V b,V c,V p){
 V x;
 for(int j=0;j<3;j++)x[j]=(p[0]*a[j]+p[1]*b[j]+p[2]*c[j])%3;
 return x;
}
struct UF {
 vector<int> u;
 UF(int n):u(n){iota(u.begin(),u.end(),0);}
 int root(int x){return u[x]==x?x:u[x]=root(u[x]);}
 void join(int x,int y){x=root(x);y=root(y);if(x!=y)u[max(x,y)]=min(x,y);}
};
using P=pair<int,int>;
int main(){
 prep();
 for(id=1;id<=3;id++){
  init(id);
  vector<int> v;
  map<int,int> index;
  for(int x=1;x<N;x++)if(x<inv[x]&&dista[x]>=10){index[x]=v.size();v.push_back(x);}
  vector<P> edges;map<P,int> pos;
  for(int j=0;j<v.size();j++)for(int k=j+1;k<v.size();k++){
   int a=v[j],b=v[k];
   if(min(dista[sum(a,b)],dista[minus3(a,b)])>=9){
    pos[{j,k}]=edges.size();edges.emplace_back(j,k);
   }
  }
  UF one(v.size()),two(edges.size());
  auto act=[&](array<int,17> dst,array<int,17> sgn){
   vector<int> f;
   for(int x:v){
    int z[17]={};
    for(int j=3;j<17;j++){z[dst[j]]=x%3*sgn[j]%3;x/=3;}
    int r=0;
    for(int j=16;j>=3;j--){
     int q=z[j];
     for(int h=0;h<3;h++)q-=z[h]*col(j)[2-h];
     r=r*3+(q+18)%3;
    }
    int img=index.at(min(r,inv[r]));
    one.join(f.size(),img);f.push_back(img);
   }
   for(int j=0;j<edges.size();j++){
    auto [a,b]=edges[j];
    two.join(j,pos.at(minmax(f[a],f[b])));
   }
  };
  for(int j=1;j<17;j++)for(int k=0;k<j;k++)if(col(j)==col(k)){
   array<int,17> perm,s;iota(perm.begin(),perm.end(),0);s.fill(1);
   swap(perm[j],perm[k]);act(perm,s);
  }
  vector<V> vs;
  for(int i=1;i<27;i++)vs.push_back({i/9,i/3%3,i%3});
  int aut=0;
  for(V a:vs)for(V b:vs)for(V c:vs){
   if((a[0]?a[0]:a[1]?a[1]:a[2])==2)continue;
   int d=0;for(int i=0;i<3;i++)d+=a[i]*(b[(i+1)%3]*c[(i+2)%3]-c[(i+1)%3]*b[(i+2)%3]);
   if(d%3==0)continue;
   array<int,17> perm,s;bool used[17]={};int j=0;
   for(;j<17;j++){
    V p=mul(a,b,c,col(j));
    int sign=1;
    for(int x:p)if(x){sign=x;break;}
    for(int &x:p)x=x*sign%3;
    int k=0;while(k<17&&(used[k]||col(k)!=p))k++;
    if(k==17)break;
    used[k]=true;perm[j]=k;s[j]=sign;
   }
   if(j==17){aut++;act(perm,s);}
  }
  fprintf(stderr,"id %d aut %d single %zu pair %zu\n",id,aut,v.size(),edges.size());
  for(int i=0;i<v.size();i++)if(one.root(i)==i)printf("%d %d 0\n",id,v[i]);
  for(int i=0;i<edges.size();i++)if(two.root(i)==i)printf("%d %d %d\n",id,v[edges[i].first],v[edges[i].second]);
  fflush(stdout);
 }
}
