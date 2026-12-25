#include <algorithm>
#include <cassert>
#include <cstdio>
#include <vector>
#include <array>
#include <map>
#include <set>
#include <cstdint>
#include <omp.h>
using namespace std;
const char* rows[][3]={ROWS};
int sym[][18]={MAPS};
int reps[][3]={REPS};
using F=unsigned;
const int N=4782969;
const F M=(1<<14)-1;
int enc[1<<14]; F words[N]; unsigned char orig[N];
inline F neg(F a){return (a>>14)|((a&M)<<14);}
inline int index3(F v){return enc[v&M]+2*enc[v>>14];}
inline F add3(F a,F b){
 F r=a|b;
 return neg(a&b)|((a^b)&~neg(r));
}
F readmask(int k){F a=0;for(int i=0;k;i++,k/=3)if(k%3)a|=1u<<(i+14*(k%3-1));return a;}
void prepare(int id){
 vector<pair<F,int>> d;
 for(int v=0;v<27;v++){
  int a=v%3,b=v/3%3,c=v/9;F m=0;
  for(int j=3;j<17;j++){
   int t=((rows[id][0][j]-48)*a+(rows[id][1][j]-48)*b+(rows[id][2][j]-48)*c)%3;
   if(t)m|=1u<<(j-3+14*(t-1));
  }
  d.push_back({m,(a!=0)+(b!=0)+(c!=0)});
 }
 #pragma omp parallel for num_threads(6)
 for(int x=0;x<N;x++){
  int best=17;F w=words[x];
  for(auto [m,k]:d){
   F dif=m^w;
   best=min(best,k+__builtin_popcount((dif|(dif>>14))&M));
  }
  orig[x]=best;
 }
}
struct Orbits{
 vector<int> id;
 vector<int> lead;
 vector<array<F,14>> ops;
 Orbits(int j):id(N,-1){
  for(auto& f:sym)if(f[0]==j){
   array<F,14> op{};
   for(int i=3;i<17;i++){
    int z[17]={};
    for(int h=1;h<=17;h++)if(abs(f[h])==i+1)z[h-1]=f[h]>0?1:2;
    int out=0;
    for(int c=16;c>=3;c--){
     int d=z[c];
     for(int a=0;a<3;a++)d-=z[2-a]*(rows[j][a][c]-48);
     out=out*3+(12+d)%3;
    }
    op[i-3]=words[out];
   }
   ops.push_back(op);
  }
 }
 F image(F a,int k)const{
  F b=0;
  while(a){int i=__builtin_ctz(a);a&=a-1;F t=ops[k][i%14];b=add3(b,i>=14?neg(t):t);}
  return b;
 }
 void build(){
  for(int i=N-1;i>=0;i--)if(orig[i]>=9&&id[i]<0){
   lead.push_back(i);id[i]=i;
   vector<F> q{words[i]};
   for(int k=0;k<q.size();k++){
    auto save=[&](F x){int j=index3(x);assert(orig[i]==orig[j]);if(id[j]<0){id[j]=i;q.push_back(x);}else assert(id[j]==i);};
    save(neg(q[k]));
    for(int l=0;l<ops.size();l++)save(image(q[k],l));
   }
  }
 }
 void verify(int j){
  using P=pair<int,int>;
  auto norm=[](F v){return min(index3(v),index3(neg(v)));};
  auto pairkey=[&](F a,F b)->P{int x=norm(a),y=norm(b);return {min(x,y),max(x,y)};};
  set<P> covered;
  for(auto& r:reps)if(r[0]==j){
   P a=pairkey(words[r[1]],words[r[2]]);if(covered.count(a))continue;
   vector<P> q{a};covered.insert(a);
   for(int k=0;k<q.size();k++)for(int l=0;l<ops.size();l++){
    P b=pairkey(image(words[q[k].first],l),image(words[q[k].second],l));
    if(covered.insert(b).second)q.push_back(b);
   }
  }
  vector<F> h{0};
  for(int x=0;x<N;x++)if(orig[x]>=10&&norm(words[x])==x){
   for(F b:h)if(orig[index3(add3(words[x],b))]>=9&&orig[index3(add3(words[x],neg(b)))]>=9)
    assert(covered.erase(pairkey(words[x],b))==1);
   h.push_back(words[x]);
  }
  assert(covered.empty());
 }
};
struct Test{
 int d;
 vector<unsigned char> w;
 vector<F> h,piv;
 Orbits& o;
 long long num[6]{};
 Test(int r,int u,int v,Orbits& a):d(r),w(orig,orig+N),o(a){
  for(int s:{u,v})if(s){
   vector<unsigned char> old=w;
   for(int i=0;i<N;i++){
    int p=index3(add3(words[s],words[i]));
    w[p]=min((int)w[p],1+(int)old[i]);
    w[i]=min((int)w[i],1+(int)old[p]);
   }
  }
  for(int i=1;i<N;i++)if(w[i]>=9)h.push_back(words[i]);
  if(d==6){for(int i:o.lead)piv.push_back(words[i]);}
  else piv=h;
 }
 bool ok(F y,const F* base,int n){
  int lim=1;for(int i=0;i<n;i++)lim*=3;
  for(int k=1;k<lim;k++){
   int s=1,m=1;F z=y;int x=k;
   for(int i=0;x;i++,x/=3)if(x%3){z=add3(z,x%3==1?base[i]:neg(base[i]));m++;s+=x%3;}
   if(m==2)continue;
   if(w[index3(z)]+m+(s%3!=0)<11)return false;
  }
  return true;
 }
 void step(F* a,int n,const vector<F>& cand,long long* ct){
  for(int j=0;j<cand.size();j++){
   F x=a[n]=cand[j];ct[n+1]++;
   if(n+1==d-1){
    printf("FOUND %d",d);for(int k=0;k<=n;k++)printf(" %d",index3(a[k]));printf("\n");fflush(stdout);abort();
   }
   vector<F> children;
   for(int k=j+1;k<cand.size();k++){
    F y=cand[k];int dif=index3(add3(x,neg(y)));
    if(w[dif]<9||w[index3(add3(x,y))]<8)continue;
    if(d==6&&(o.id[dif]>index3(a[0])||o.id[index3(y)]>index3(a[0])))continue;
    if(n==0||ok(y,a,n+1))children.push_back(y);
   }
   if(!children.empty())step(a,n+1,children,ct);
  }
 }
 void run(){
  #pragma omp parallel for schedule(dynamic) num_threads(6)
  for(int i=0;i<piv.size();i++){
   F a[6]={piv[i]};long long ct[6]={};vector<F> choices;
   int key=index3(a[0]);
   for(F x:h){
    int v=index3(x);
    if(d==6?o.id[v]>key:v<=key)continue;
    int diff=index3(add3(x,neg(a[0])));
    if(w[diff]<9||(d==6&&o.id[diff]>key))continue;
    if(w[index3(add3(x,a[0]))]>=8)choices.push_back(x);
   }
   step(a,1,choices,ct);
   #pragma omp critical
   for(int j=0;j<6;j++)num[j]+=ct[j];
  }
  printf("complete %d %zu %zu %lld %lld %lld %lld\n",d,h.size(),piv.size(),num[2],num[3],num[4],num[5]);fflush(stdout);
 }
};
int main(){
 for(int i=1;i<=M;i++)enc[i]=3*enc[i/2]+i%2;
 for(int i=0;i<N;i++){words[i]=readmask(i);assert(index3(words[i])==i);}
 for(int j=0;j<4;j++){
  prepare(j);Orbits o(j);o.build();o.verify(j);
  printf("covered %d\n",j);fflush(stdout);
  for(auto& r:reps)if(r[0]==j)Test(r[2]?4:5,r[1],r[2],o).run();
  Test(6,0,0,o).run();
 }
}
