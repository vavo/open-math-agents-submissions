#include <algorithm>
#include <cstdio>
#include <array>
#include <vector>
#include <cassert>
using namespace std;
using F=unsigned char;
F mul[256][256],val[6][4][256][4];
int weight[256], step[4][8][4];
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
 int p[6][3]={{2,17,91},{51,228,111},{78,9,38},{90,233,3},{15,127,171},{11,21,210}};
 for(int s=0;s<4;s++)for(int m=0;m<256;m++){
  weight[m]=__builtin_popcount(m);
  for(int j=0;j<8;j++)if((m>>j)&1)for(int i=0;i<4;i++){
   for(int h=0;h<6;h++){
    int v=1,pos=0;
    for(int k=0;k<3;k++){
     int x=sign(i,k)*(base[s][k]+2*((j>>k)&1));
     pos=pos*25+x;
     v=mul[v][power(p[h][k],x)];
    }
    val[h][s][m][i]^=v;
    step[s][j][i]=pos;
   }
  }
 }
}
inline F det(int h,int a,int b,int c,int d){
 auto A=val[h][0][a],B=val[h][1][b],C=val[h][2][c],D=val[h][3][d];
 auto pair=[](F x,F y,F z,F t){return mul[x][y]^mul[z][t];};
 return mul[pair(A[0],A[1],B[0],B[1])][pair(A[2],A[3],B[2],B[3])]
 ^mul[pair(C[0],C[1],D[0],D[1])][pair(C[2],C[3],D[2],D[3])]
 ^mul[pair(A[0],D[1],C[0],B[1])][pair(D[2],A[3],B[2],C[3])]
 ^mul[pair(B[0],C[1],D[0],A[1])][pair(C[2],B[3],A[2],D[3])]
 ^mul[pair(A[0],C[1],D[0],B[1])][pair(D[2],B[3],A[2],C[3])]
 ^mul[pair(B[0],D[1],C[0],A[1])][pair(C[2],A[3],B[2],D[3])];
}
bool exact(int a,int b,int c,int d){
 int mask[]={a,b,c,d},pm[]={0,1,2,3};
 array<unsigned char,15625> z{};
 do{
  vector<int> w[4];
  for(int i=0;i<4;i++){
   int s=i^pm[i];
   for(int j=0;j<8;j++)if(mask[s]&(1<<j))w[i].push_back(step[s][j][i]);
  }
  for(int x:w[0])for(int y:w[1])for(int t:w[2])for(int u:w[3])z[7812+x+y+t+u]^=1;
 }while(next_permutation(pm,pm+4));
 z[7812]^=1;
 return count(z.begin(),z.end(),1)==0;
}
int main(){
 init();
 long long done=0,second=0,check=0,found=0;
 vector<int> by[9];
 for(int i=0;i<256;i++)by[weight[i]].push_back(i);
 #pragma omp parallel for schedule(dynamic) num_threads(8) reduction(+:done,second,check,found)
 for(int a=0;a<256;a++)for(int b=0;b<256;b++)for(int c=0;c<256;c++){
  int w=weight[a]+weight[b]+weight[c];
  for(int l=1-w%2;l<=8;l+=2){
   if(w+l<3||w+l>21)continue;
   for(int d:by[l]){
    done++;
    if(det(0,a,b,c,d)!=1)continue;
    second++;
    int h=1;
    while(h<6&&det(h,a,b,c,d)==1)h++;
    if(h!=6)continue;
    check++;
    if(exact(a,b,c,d)){
     found++;
     printf("unit %d %d %d %d %d\n",w+l,a,b,c,d);
    }
   }
  }
 }
 printf("checked %lld second %lld exact %lld found %lld\n",done,second,check,found);
}
