#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using W=uint64_t;
using Z=__uint128_t;
constexpr int N=20000;
W P[N+1];
bool ok5[5][5][5][5];
int main(){
 double t=omp_get_wtime();
 for(int p=2;p<=N;p++)if(!P[p]){
   for(int i=p;i<=N;i+=p)
     for(int a=i;a%p==0;a/=p)P[i]+=p*p;
 }
 for(int g=0;g<5;g++)for(int j=0;j<5;j++)
 for(int p=1;p<5;p++)for(int r=1;r<5;r++)for(int q=1;q<5;q++)
   ok5[g][j][(j*q*r+25-p*p)%5][(g*g*p*p+50-q*q-r*r)%5]=1;
 W pairs=0,tries=0,seeds=0;
 #pragma omp parallel for num_threads(12) schedule(dynamic,8) reduction(+:pairs,tries,seeds)
 for(W g=2;g<=N;g++){
   W B=P[g];
   for(W j=1;j<=N;j++){
     W D=P[j];
     if((D+2)%24!=g*g%24||gcd(j,W(24))!=gcd(B+1,W(24)))continue;
     if(!ok5[g%5][j%5][B%5][D%5])continue;
     W k=g*g*j,E=g*g*B+D;
     if(k-2>E)continue;
     pairs++;
     // Reduced positive solutions: u<=v<=ku/2, (k-2)*u^2<=E.
     for(W u=1;(k-2)*u*u<=E;u++){
       tries++;
       W a=k*u,b=E+u*u;
       if(Z(a)*a<4*Z(b))continue;
       Z disc=Z(a)*a-4*Z(b);
       W z=sqrtl((long double)disc);
       while(Z(z)*z>disc)--z;
       while(Z(z+1)*(z+1)<=disc)++z;
       if(Z(z)*z!=disc||(a-z)%2)continue;
       W v=(a-z)/2;
       if(v<u)continue;
       assert(Z(u)*u+Z(v)*v+E==Z(k)*u*v);
       seeds++;
       #pragma omp critical
       cout<<g<<" "<<j<<" "<<u<<" "<<v<<" "<<B<<" "<<D<<'\n';
     }
   }
 }
 cerr<<"pairs "<<pairs<<" u tested "<<tries<<" seeds "<<seeds<<" seconds "<<omp_get_wtime()-t<<endl;
}
