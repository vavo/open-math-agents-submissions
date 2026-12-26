#include <iostream>
#include <numeric>
#include <cmath>
#include <omp.h>
using namespace std;
using I=__int128;
struct K {I x,y;};
K operator*(K a,K b){return {a.x*b.x+2*a.y*b.y,a.x*b.y+a.y*b.x};}
K operator*(I n,K a){return {n*a.x,n*a.y};}
K operator+(K a,K b){return {a.x+b.x,a.y+b.y};}
int main(){
 constexpr int B=620;
 long long hits=0;
 #pragma omp parallel for num_threads(8) schedule(dynamic) reduction(+:hits)
 for(int c=1;c<=B;c++)
  for(int a=-B;a<=B;a++)for(int b=1;b<=B;b++){
   K w{a,b},r=w*w;
   K E=6*r+(-10*c)*w+K{3*c*c,0},F=3*w+K{-2*c,0},D=3*r+(-12*c)*w+K{5*c*c,0};
   K A=E*F,Q=D*D;
   if(A.y*Q.x==A.x*Q.y && gcd(gcd(a,b),c)==1){
    ++hits;
    #pragma omp critical
    cout<<"ratio "<<a<<" "<<b<<" "<<c<<"\n";
   }
  }
 cout<<"bound "<<B<<" hits "<<hits<<endl;
}
