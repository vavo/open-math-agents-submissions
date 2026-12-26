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
int off[3][4];
int idx(int s,int x,int y,int z){return 27*s+9*x+3*y+z;}
U bit(int s,int i,int j,int k){return U(1)<<idx(s,i,j,k);}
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
int low(U a){return (uint64_t)a?__builtin_ctzll(a):64+__builtin_ctzll(a>>64);}
int wt(U a){return __builtin_popcountll(a)+__builtin_popcountll(a>>64);}
V value(U mask,int h){
 V v{};
 for(;mask;mask&=mask-1)v=v^vecs[h][low(mask)];
 return v;
}
struct Plane{int l,r; U mask;};
using Vec=vector<Plane>;
vector<int> axis[3][4];
Vec pairs2[3][4][4];
int pos(int r,int code,int j,int k){
 int mid=(sign(j,r)==1?0:1);
 return 2*k+(base[j][r]^((code>>mid)&1));
}
void prepAxis(int r,int code){
 for(int w=1;w<4096;w++)if(__builtin_popcount(w)&1){
  V m{};
  for(int j=0;j<12;j++)if(w>>j&1){
   int b[3]={};b[r]=pos(r,code,j/3,j%3);
   m=m^point(b[0],b[1],b[2],j/3,0,false);
  }
  if(m.determinant()==1)axis[r][code].push_back(w);
 }
}
Vec project(int r,int a,int b){
 int u=(r+1)%3;
 Vec out;
 V p[6][36],v[16];
 U m[36],tog[16];
 for(int j=0;j<36;j++){
  int s=j/9,i=j/3%3,k=j%3;
  int t[3]={};t[r]=i;t[u]=k;
  m[j]=bit(s,t[0],t[1],t[2]);
  t[r]=pos(r,a,s,i);t[u]=pos(u,b,s,k);
  for(int h=0;h<6;h++)p[h][j]=point(t[0],t[1],t[2],s,h,false);
 }
 int ns=0;
 for(int j=0;j<36;j++)if(j%3 && j/3%3){
  int x=j-j%3,y=j-3*(j/3%3),o=j-j%9;
  tog[ns]=m[j]^m[x]^m[y]^m[o];
  v[ns++]=p[0][j]^p[0][x]^p[0][y]^p[0][o];
 }
 for(int l:axis[r][a])for(int d:axis[u][b]){
  int err=0;
  for(int s=0;s<4;s++)err|=__builtin_parity(((l^d)>>(s*3))&7);
  if(err)continue;
  U mask=0;V val{};
  for(int s=0;s<4;s++)for(int i=0;i<3;i++){
   if(l>>(s*3+i)&1){mask^=m[s*9+i*3];val=val^p[0][s*9+i*3];}
   if(i&&(d>>(s*3+i)&1)){mask^=m[s*9+i]^m[s*9];val=val^p[0][s*9+i]^p[0][s*9];}
  }
  for(int it=0;it<65536;it++){
   if(it){int j=__builtin_ctz(it);mask^=tog[j];val=val^v[j];}
   if(val.determinant()!=1)continue;
   int h=1;
   for(;h<6;h++){
    V cur{};
    for(U w=mask;w;w&=w-1){
     int j=low(w),z[3]={j/9%3,j/3%3,j%3};
     cur=cur^p[h][9*(j/27)+3*z[r]+z[u]];
    }
    if(cur.determinant()!=1)break;
   }
   if(h==6)out.push_back({l,d,mask});
  }
 }
 return out;
}
U group[4]; vector<U> basis[4];
U spine(int r,int d){
 U z=0;
 for(int j=0;j<12;j++)if(d>>j&1){
  int t[3]={};t[r]=j%3;z^=bit(j/3,t[0],t[1],t[2]);
 }
 return z;
}
void run(int a,int b,int c){
 int cod[3]={a,b,c};
 for(int s=0;s<4;s++)for(int j=0;j<27;j++)for(int h=0;h<6;h++)
  vecs[h][s*27+j]=point(pos(0,a,s,j/9),pos(1,b,s,j/3%3),pos(2,c,s,j%3),s,h,false);
 auto& yz=pairs2[1][b][c];
 auto& zx=pairs2[2][c][a];
 vector<int> left[4096];map<int,vector<int>> edges;
 for(int j=0;j<(int)yz.size();j++)left[yz[j].l].push_back(j);
 for(int j=0;j<(int)zx.size();j++)edges[4096*zx[j].l+zx[j].r].push_back(j);
 vector<U> seeds;
 for(auto t:pairs2[0][a][b])for(int i:left[t.r]){
  auto e=yz[i];auto it=edges.find(4096*e.r+t.l);
  if(it==edges.end())continue;
  for(int j:it->second){
   U seed=t.mask^e.mask^zx[j].mask^spine(0,t.l)^spine(1,t.r)^spine(2,e.r);
   for(int s=0;s<4;s++)if(__builtin_parity((t.l>>(3*s))&7))seed^=bit(s,0,0,0);
   seeds.push_back(seed);
  }
 }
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
      if(cnt<21)printf("inspect %d%d%d %d %016llx%016llx\n",cod[0],cod[1],cod[2],cnt,(unsigned long long)(z>>64),(unsigned long long)z);
     }
    }
   }
  }
 }
 printf("type %d%d%d %zu tested %lld found %lld at21 %lld\n",cod[0],cod[1],cod[2],seeds.size(),done,found,seen);fflush(stdout);
}
int main(){
 init();
 for(int s=0;s<4;s++){
  group[s]=((U(1)<<27)-1)<<(27*s);basis[s]={0};
  for(int i=1;i<3;i++)for(int j=1;j<3;j++)for(int k=1;k<3;k++){
   U u=0;
   for(int x:{0,i})for(int y:{0,j})for(int z:{0,k})u^=bit(s,x,y,z);
   int l=basis[s].size();
   for(int t=0;t<l;t++)basis[s].push_back(basis[s][t]^u);
  }
 }
 for(int r=0;r<3;r++)for(int j=0;j<4;j++)prepAxis(r,j);
 #pragma omp parallel for schedule(dynamic) num_threads(8)
 for(int w=0;w<48;w++){
  int r=w/16,a=w/4%4,b=w%4;
  pairs2[r][a][b]=project(r,a,b);
  printf("projection %d%d%d %zu\n",r,a,b,pairs2[r][a][b].size());fflush(stdout);
 }
 for(int w=0;w<64;w++){
  int a=w/16,b=w/4%4,c=w%4;
  if(w<=16*b+4*c+a&&w<=16*c+4*a+b)run(a,b,c);
 }
}
