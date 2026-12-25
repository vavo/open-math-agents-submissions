#include <cstdio>
#include <algorithm>
#include <vector>
#include <cstdint>
using namespace std;
using U=uint64_t;
using W=__uint128_t;
constexpr int M=999999,R=39;
struct Cell{
 U lo,hi,n,extra;
 void add(const Cell &y,U p){
   if(!y.n)return;
   if(!n||lo>p*y.lo)lo=p*y.lo;
   hi=max(hi,p*y.hi);
   n+=y.n;extra|=y.extra|((p%9==0)?1:0)|((p%25==0)?2:0)|((p%3==0)?4:0)|((p%5==0)?8:0);
 }
};
Cell tab[R+1][M/2+1];
bool prime(U n){
 for(U p:{2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97})if(n%p==0)return n==p;
 int s=__builtin_ctzll(n-1);
 for(U a:{2,325,9375,28178,450775,9780504,1795265022}){
    if(a%n==0)continue;
    U y=1;
    for(U t=(n-1)>>s;t;t>>=1){
       if(t&1)y=W(y)*a%n;
       a=W(a)*a%n;
    }
    if(y==1||y==n-1)continue;
    int i=1;
    for(;i<s;i++)if((y=W(y)*y%n)==n-1)break;
    if(i==s)return false;
 }
 return true;
}
void out(const char* tag,U m,int r,Cell f){
 printf("%s D=%lu r=%d k=%lu size=%lu min=%lu max=%lu R=%.12f\n",tag,m,r,m<<r,f.n,f.lo,f.hi,double(f.lo)/(m<<r));
}
int main(){
 tab[0][0]={1,1,1};
 for(int d=1;d<=M;d+=2){
   for(int c=1;c<=R;c++){
     U p=(U(d)<<c)+1;
     if(!prime(p))continue;
     for(int r=R;r>=c;r--){
       U mul=p;
       for(U h=d;h<=M;){
         for(int j=1;j<=M/h;j+=2)tab[r][j*h/2].add(tab[r-c][j/2],mul);
         if(p>M/h)break;
         h*=p;mul*=p;
       }
     }
   }
   if(d%100000==1){printf("d=%d\n",d);fflush(stdout);}
 }
 int good=0,bad=0,sec=0,relax=0,small=0,overs=0;
 int obs[2][16]{};double peak=0,top=0;
 for(int m=1;m<=M;m+=2){
    Cell even{};
    for(int r=0;r<=R;r++){
      Cell z=tab[r][m/2];
      even.lo*=2;even.hi*=2;even.add(z,2);
      Cell f=even;f.add(z,1);
      if(!f.n)continue;
      U k=U(m)<<r;
      if(f.hi==2*f.lo){
        good++;
        if (f.n!=2){
         int j=(f.extra&3)+4*(f.lo%3==0)+8*(f.lo%5==0);
         if(!obs[0][j]++)printf("primary j=%d ",j),out("example",m,r,f);
        }
        if(f.n!=2&&(f.n%2==0||(f.lo%5==0&&f.n%4!=1))){if(bad++<30)out("DIRECT",m,r,f);}
        if(f.n==2&&W(12)*f.lo+7>W(21)*k){if(overs++<15)out("EXCESS",m,r,f);}
        if(f.n==2&&double(f.lo)/k>peak){peak=double(f.lo)/k;out("two",m,r,f);}
        if(double(f.lo)/k>top){top=double(f.lo)/k;out("top",m,r,f);}
      }else if(f.hi<2*f.lo){
        int j=f.extra;
        if(!obs[1][j]++)printf("secondary j=%d ",j),out("example",m,r,f);
        if(sec++<1)out("secondary",m,r,f);
        if(f.n%4){if(relax++<20)out("RESIDUE",m,r,f);}
        if(W(9)*f.hi<=W(35)*k){if(small++<12)out("SMALL",m,r,f);}
      }
    }
 }
 for(auto &v:obs){for(int i:v)printf("%d ",i);puts("");}
 printf("primary=%d direct=%d excess=%d secondary=%d residue=%d small=%d\n",good,bad,overs,sec,relax,small);
}
