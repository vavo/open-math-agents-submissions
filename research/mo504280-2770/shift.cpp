#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdint>
#include <vector>
#include <numeric>
using namespace std;
using ll=long long;
using mask=uint64_t;
struct F{int a,b,c,d;mask x,y;};
mask digits(int n,int p,bool negative=false){
 mask out=0;
 while(n){int d=n%p;out|=1ULL<<(negative?p-1-d:d);n/=p;}
 return out;
}
int best=64,ind=64;
bool go(int A,int B,int z[3],int p,bool shared){
 vector<F> v[3];
 for(int j=0;j<3;j++){
   int u=(z[j]+B)/2,w=(z[j]-B)/2;
   for(int a=1;a<=w;a++){
     if(w%a||A%a||u%(A/a))continue;
     int b=A/a,c=u/b,d=w/a;
     mask x=1|digits(a,p)|digits(c,p), y=(1ULL<<(p-1))|digits(b-1,p)|digits(d-1,p,true);
     if(!(x&y))v[j].push_back({a,b,c,d,x,y});
   }
   if(v[j].empty())return false;
 }
 for(auto i:v[0])for(auto j:v[1])for(auto k:v[2]){
    if(shared&&((i.x|j.x|k.x)&(i.y|j.y|k.y)))continue;
    printf("shared=%d base=%d A=%d B=%d startConst=%d",shared,p,A,B,-k.c*k.d);
    for(auto t:{k,j,i})printf(" (%dT+%d)(%dT-%d)",t.a,t.c,t.b,t.d);
    puts("");fflush(stdout);return true;
 }
 return false;
}
int main(){
 // Parametrize z0^2,z1^2,z2^2 via the two legs of a Pythagorean triangle.
 for(int m=2;m<=80;m++){
   for(int n=1;n<m;n++)if(gcd(n,m)==1&&(m-n)%2){
    int a=m*m-n*n,b=2*m*n;
    for(int r=1;r*(a+b)<=30000;r++){
     int z[]={abs(a-b)*r,(m*m+n*n)*r,(a+b)*r};
     int A=a*b*r*r/2;
     for(int B=-z[0]+2;B<z[0];B+=2){
       if((z[0]*z[0]-B*B)%(4*A))continue;
       for(int p=3;p<ind;p++)if(go(A,B,z,p,false)){ind=p;break;}
       for(int p=ind;p<best;p++)if(go(A,B,z,p,true)){best=p;break;}
       if(best==3)return 0;
     }
    }
   }
   if(m%5==0)printf("m=%d best=%d ind=%d\n",m,best,ind);
 }
}
