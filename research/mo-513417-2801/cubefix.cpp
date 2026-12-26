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
using U=uint64_t;
constexpr int n=5;
int idx[6][6][6],x[64],y[64],z[64],coset[64],nc,corner;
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
V vecs[6][64];
V point(int i,int j,int k,int s,int h,bool plane){
 int p[6][3]={{2,17,91},{51,228,111},{78,9,38},{90,233,3},{15,127,171},{11,21,210}};
 V v{};
 for(int r=0;r<4;r++)v.a[s][r]=mul[mul[power(p[h][0],i*sign(r,0))][power(p[h][1],j*sign(r,1))]][plane?1:power(p[h][2],k*sign(r,2))];
 return v;
}
int label(int a,int b){return (a&1) ? ((b&1)?1:3):((b&1)?2:0);}
U bit(int i,int j,int k){return U(1)<<idx[i][j][k];}
V value(U mask,int h){
 V v{};
 for(;mask;mask&=mask-1)v=v^vecs[h][__builtin_ctzll(mask)];
 return v;
}
struct Plane{int l,r;U side[3];};
vector<Plane> planes;
void project(){
 V pt[6][25];
 for(int i=0;i<25;i++)for(int h=0;h<6;h++)pt[h][i]=point(i/n,i%n,0,label(i/n,i%n),h,true);
 V u{};
 for(int it=1;it<(1<<25);it++){
  int mask=it^(it>>1);
  u=u^pt[0][__builtin_ctz(it)];
  if(!(it&1)||u.determinant()!=1)continue;
  bool ok=true;
  for(int h=1;h<6;h++){
   V v{};
   for(int w=mask;w;w&=w-1)v=v^pt[h][__builtin_ctz(w)];
   if(v.determinant()!=1){ok=false;break;}
  }
  if(!ok)continue;
  Plane t{};
  for(int w=mask;w;w&=w-1){
   int d=__builtin_ctz(w),i=d/n,j=d%n,k=(i^j^corner)&1;
   t.l^=1<<(2*i+(j&1));t.r^=1<<(2*j+k);
   t.side[0]^=bit(i,j,k);
   t.side[1]^=bit(k,i,j)^bit(k,i,j&1);
   t.side[2]^=bit(j,k,i)^bit(j,k,i&1)^bit(j&1,k,i)^bit(j&1,k,i&1);
  }
  planes.push_back(t);
 }
}
vector<pair<U,V>> basis;
void run(){
 planes.clear();nc=0;
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++)if(((i^j^k)&1)==corner){
  int d=nc++;
  idx[i][j][k]=d;x[d]=i;y[d]=j;z[d]=k;coset[d]=label(i,j);
  for(int h=0;h<6;h++)vecs[h][d]=point(i,j,k,coset[d],h,false);
 }
 basis={{0,V{}}};
 for(int d=0;d<nc;d++)if(min({x[d],y[d],z[d]})>=2){
  U u=0;
  for(int i:{x[d],x[d]&1})for(int j:{y[d],y[d]&1})for(int k:{z[d],z[d]&1})u^=bit(i,j,k);
  int l=basis.size();V v=value(u,0);
  for(int i=0;i<l;i++)basis.push_back({basis[i].first^u,basis[i].second^v});
 }
 project();
 vector<int> left[1024];map<int,vector<int>> edges;
 for(int j=0;j<(int)planes.size();j++){
  auto t=planes[j];left[t.l].push_back(j);edges[1024*t.l+t.r].push_back(j);
 }
 vector<U> seeds;
 for(auto t:planes)for(int i:left[t.r]){
  auto b=planes[i];auto it=edges.find(1024*b.r+t.l);
  if(it!=edges.end())for(int j:it->second)seeds.push_back(t.side[0]^b.side[1]^planes[j].side[2]);
 }
 printf("corner %d nc %d planes %zu seeds %zu basis %zu\n",corner,nc,planes.size(),seeds.size(),basis.size());fflush(stdout);
 long long done=0,found=0,seen=0;
 #pragma omp parallel for schedule(dynamic,32) num_threads(8) reduction(+:done,found,seen)
 for(int i=0;i<(int)seeds.size();i++){
  U r=seeds[i];
  V v=value(r,0);
  for(auto& [m,u]:basis){
   U a=r^m;
   int cnt=__builtin_popcountll(a);
   if(cnt>21||cnt<3)continue;
   done++;
   if((v^u).determinant()!=1)continue;
   int h=1;while(h<6&&value(a,h).determinant()==1)h++;
   if(h<6)continue;
   if(cnt==21)seen++;
   else found++;
   if(cnt<21||seen<3)printf("inspect %d %d %llx\n",corner,cnt,(unsigned long long)a);
  }
 }
 printf("tested %lld found %lld at21 %lld\n",done,found,seen);fflush(stdout);
}
int main(){init();for(corner=0;corner<=1;corner++)run();}
