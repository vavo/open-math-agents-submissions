#include <cmath>
#include <iostream>
#include <numeric>
#include <algorithm>
#include <vector>
#include <array>
#include <omp.h>
using namespace std;
using I=long long;
constexpr int B=900;
constexpr int M=64*3*5*7;
struct Hit {I a,d,c,p,q;};
int main(){
 vector<char> square(M);
 for(int i=0;i<M;i++) square[i*i%M]=1;
 vector<Hit> hits;
 I tested=0,roots=0;
 long double L=7+5*sqrtl(2.L);
 double start=omp_get_wtime();
 #pragma omp parallel for num_threads(8) schedule(dynamic) reduction(+:tested,roots)
 for(I c=1;c<=B;c++){
  I C=c*c;
  vector<char> good(M);
  for(I i=0;i<M;i++)good[i]=square[(28*i*i-12*i*C+9*C*C)%M];
  for(I a=-B;a<=B;a++) for(I d=0;d<=B;d++){
   I f=a*a-2*d*d;
   if(!f||!good[(f%M+M)%M])continue;
   I D=28*f*f-12*f*C+9*C*C;
   I t=llround(sqrtl(D));if(t*t!=D||gcd(gcd(a,d),c)!=1)continue;
   ++tested;
   for(I p:{10*f-3*C+t,10*f-3*C-t}){
    I q=12*f;if(!p)continue;
    ++roots;
    long double w=(long double)p/q,delta=(long double)f/C;
    long double b=(a+d*sqrtl(2.L))/c;
    long double s=L*powl(b,6);
    long double H=(3-2*w)/(delta*delta)-(7-30*w+30*w*w-4*w*w*w);
    long double e=fabsl(s*H)/2+fabsl(w*powl(delta,4)/s);
    if(e>2.829L)continue;
    I g=gcd(p,q);
    #pragma omp critical
    hits.push_back({a,d,c,p/g,q/g});
   }
  }
 }
 for(auto h:hits) cout<<"hit "<<h.a<<" "<<h.d<<" "<<h.c<<" "<<h.p<<" "<<h.q<<"\n";
 cout<<"bound "<<B<<" discriminants "<<tested<<" roots "<<roots<<" shortlist "<<hits.size()<<" seconds "<<omp_get_wtime()-start<<endl;
}
