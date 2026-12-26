#include <algorithm>
#include <cstdio>
#include <array>
#include <vector>
#include <cassert>
using namespace std;
using F=unsigned char;
F mul[256][256];

constexpr int base[4][3]={{0,0,0},{1,1,0},{0,1,1},{1,0,1}};
int sign(int i,int k){return i==0||i==k+1?1:-1;}
F power(F a,int n){
 int r=1;
 for(n=(n+255)%255;n;n>>=1,a=mul[a][a])if(n&1)r=mul[r][a];
 return r;
}
void init(){
 for(int i=0;i<256;i++)for(int j=0;j<256;j++){
  int a=i,c=0;
  for(int b=j;b;b>>=1){
   if(b&1)c^=a;
   a=(a<<1)^((a&128)?285:0);
  }
  mul[i][j]=c;
 }
}
#include <map>
#include <cstdint>
using U=__uint128_t;
constexpr int n=6;
int idx[6][6][6],x[108],y[108],z[108],coset[108],nc,corner;
struct V {
 F a[4][4];
 V operator^(const V& b) const{
  V out;
  for(int i=0;i<4;i++)for(int j=0;j<4;j++)out.a[i][j]=a[i][j]^b.a[i][j];
  return out;
 }
 F determinant() const{
  auto A=a[0],B=a[1],C=a[2],D=a[3];
  auto pair=[](F x,F y,F z,F t){return mul[x][y]^mul[z][t];};
  return mul[pair(A[0],A[1],B[0],B[1])][pair(A[2],A[3],B[2],B[3])]
 ^mul[pair(C[0],C[1],D[0],D[1])][pair(C[2],C[3],D[2],D[3])]
 ^mul[pair(A[0],D[1],C[0],B[1])][pair(D[2],A[3],B[2],C[3])]
 ^mul[pair(B[0],C[1],D[0],A[1])][pair(C[2],B[3],A[2],D[3])]
 ^mul[pair(A[0],C[1],D[0],B[1])][pair(D[2],B[3],A[2],C[3])]
 ^mul[pair(B[0],D[1],C[0],A[1])][pair(C[2],A[3],B[2],D[3])];
 }
};
V vecs[6][108];
V point(int i,int j,int k,int s,int h,bool plane){
 int p[6][3]={{2,17,91},{51,228,111},{78,9,38},{90,233,3},{15,127,171},{11,21,210}};
 V v{};
 for(int r=0;r<4;r++)v.a[s][r]=mul[mul[power(p[h][0],i*sign(r,0))][power(p[h][1],j*sign(r,1))]][plane?1:power(p[h][2],k*sign(r,2))];
 return v;
}
int label(int a,int b){return (a&1) ? ((b&1)?1:3):((b&1)?2:0);}
U bit(int i,int j,int k){return U(1)<<idx[i][j][k];}
int low(U a){return (uint64_t)a?__builtin_ctzll(a):64+__builtin_ctzll(a>>64);}
int wt(U a){return __builtin_popcountll(a)+__builtin_popcountll(a>>64);}
V value(U mask,int h){
 V v{};
 for(;mask;mask&=mask-1)v=v^vecs[h][low(mask)];
 return v;
}
struct Plane{int l,r;U side[3];};
vector<Plane> planes;
void project(){
 V pt[6][36],dirs[16];
 for(int i=0;i<36;i++)for(int h=0;h<6;h++)pt[h][i]=point(i/n,i%n,0,label(i/n,i%n),h,true);
 vector<int> axes;
 for(int r=1;r<4096;r++){
  V v{};
  for(int i=0;i<12;i++)if(r&(1<<i))v=v^point(i/2,0,0,label(i/2,i%2),0,true);
  if(v.determinant()==1&&(__builtin_popcount(r)&1))axes.push_back(r);
 }
 auto bit2=[](int i,int j){return 1ULL<<(6*i+j);};
 uint64_t toggle[16];
 int d=0;
 for(int i=2;i<6;i++)for(int j=2;j<6;j++){
  toggle[d]=bit2(i,j)^bit2(i,j&1)^bit2(i&1,j)^bit2(i&1,j&1);
  dirs[d]=pt[0][6*i+j]^pt[0][6*i+(j&1)]^pt[0][6*(i&1)+j]^pt[0][6*(i&1)+(j&1)];
  d++;
 }
 printf("axes %zu\n",axes.size());fflush(stdout);
 #pragma omp parallel for num_threads(8) schedule(dynamic)
 for(int ai=0;ai<(int)axes.size();ai++)for(int r:axes){
  int l=axes[ai],rem=r;
  uint64_t mask=0;
  for(int i=0;i<12;i++)if(l&(1<<i)){
   int a=i/2,b=i%2;
   mask^=bit2(a,b); rem^=1<<(2*b+((a^b)&1));
  }
  int err=0;
  for(int i=0;i<12;i++)if(rem&(1<<i)){
   int b=i/2,a=(b^i)&1;
   mask^=bit2(a,b);err^=1<<(2*a+(b&1));
  }
  if(err)continue;
  V u{};
  for(auto w=mask;w;w&=w-1)u=u^pt[0][__builtin_ctzll(w)];
  for(int it=0;it<65536;it++){
   if(it){int c=__builtin_ctz(it);mask^=toggle[c];u=u^dirs[c];}
   if(u.determinant()!=1)continue;
  bool ok=true;
  for(int h=1;h<6;h++){
   V v{};
   for(auto w=mask;w;w&=w-1)v=v^pt[h][__builtin_ctzll(w)];
   if(v.determinant()!=1){ok=false;break;}
  }
  if(!ok)continue;
  Plane t{};
  for(auto w=mask;w;w&=w-1){
   int d=__builtin_ctzll(w),i=d/n,j=d%n,k=(i^j^corner)&1;
   t.l^=1<<(2*i+(j&1));t.r^=1<<(2*j+k);
   t.side[0]^=bit(i,j,k);
   t.side[1]^=bit(k,i,j)^bit(k,i,j&1);
   t.side[2]^=bit(j,k,i)^bit(j,k,i&1)^bit(j&1,k,i)^bit(j&1,k,i&1);
  }
  assert(t.l==l&&t.r==r);
  #pragma omp critical
  planes.push_back(t);
  }
 }
}
vector<U> basis[4]; U group[4];
void run(){
 planes.clear();nc=0;
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++)if(((i^j^k)&1)==corner){
  int d=nc++;
  idx[i][j][k]=d;x[d]=i;y[d]=j;z[d]=k;coset[d]=label(i,j);
  for(int h=0;h<6;h++)vecs[h][d]=point(i,j,k,coset[d],h,false);
 }
 for(int i=0;i<4;i++)basis[i]={0};
 for(int i=0;i<nc;i++)group[coset[i]]|=U(1)<<i;
 for(int d=0;d<nc;d++)if(min({x[d],y[d],z[d]})>=2){
  U u=0;
  for(int i:{x[d],x[d]&1})for(int j:{y[d],y[d]&1})for(int k:{z[d],z[d]&1})u^=bit(i,j,k);
  auto& bs=basis[coset[d]]; int l=bs.size();
  for(int i=0;i<l;i++)bs.push_back(bs[i]^u);
 }
 project();
 vector<int> left[4096];map<int,vector<int>> edges;
 for(int j=0;j<(int)planes.size();j++){
  auto t=planes[j];left[t.l].push_back(j);edges[4096*t.l+t.r].push_back(j);
 }
 vector<U> seeds;
 for(auto t:planes)for(int i:left[t.r]){
  auto b=planes[i];auto it=edges.find(4096*b.r+t.l);
  if(it!=edges.end())for(int j:it->second)seeds.push_back(t.side[0]^b.side[1]^planes[j].side[2]);
 }
 printf("corner %d nc %d planes %zu seeds %zu basis %zu\n",corner,nc,planes.size(),seeds.size(),basis[0].size());fflush(stdout);
 long long done=0,found=0,seen=0;
 #pragma omp parallel for schedule(dynamic,32) num_threads(8) reduction(+:done,found,seen)
 for(int i=0;i<(int)seeds.size();i++){
  U r=seeds[i];
  vector<pair<int,U>> bs[4];
  for(int j=0;j<4;j++){
   for(U u:basis[j]){U a=(r&group[j])^u;bs[j].emplace_back(wt(a),a);}
   sort(bs[j].begin(),bs[j].end());
  }
  for(auto [wa,a]:bs[0]){
   if(wa+bs[1][0].first+bs[2][0].first+bs[3][0].first>21)break;
   for(auto [wb,b]:bs[1]){
    if(wa+wb+bs[2][0].first+bs[3][0].first>21)break;
    for(auto [wc,c]:bs[2]){
     if(wa+wb+wc+bs[3][0].first>21)break;
     V v=value(a^b^c,0);
     for(auto [wd,d]:bs[3]){
      int cnt=wa+wb+wc+wd;
      if(cnt>21)break;
      if(cnt<3)continue;
      done++;
      if((v^value(d,0)).determinant()!=1)continue;
      U z=a^b^c^d;
      int h=1;while(h<6&&value(z,h).determinant()==1)h++;
      if(h<6)continue;
      if(cnt==21)seen++;else found++;
      if(cnt<21||cnt==21)printf("inspect %d %016llx%016llx\n",cnt,(unsigned long long)(z>>64),(unsigned long long)z);
     }
    }
   }
  }
 }
 printf("tested %lld found %lld at21 %lld\n",done,found,seen);fflush(stdout);
}
int main(){init();run();}
