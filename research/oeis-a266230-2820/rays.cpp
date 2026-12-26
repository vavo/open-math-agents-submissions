// Seek y=s²t^4+pt²+qt+r, z=at³+bt²+ct+d. Eliminate x by formal square root.
// Every integral hit must survive reduction mod 65521. Recheck individually over Q.
#include <cstdio>
#include <algorithm>
using I=long long;
constexpr int P=65521;
int inv[P],sq[P];
inline int f(I a){a%=P;return a<0?a+P:a;}
inline int center(int a){return a>P/2?a-P:a;}
int main(){
 std::fill(sq,sq+P,-1);
 inv[1]=1;
 for(int i=2;i<P;i++)inv[i]=f(-I(P/i)*inv[P%i]);
 for(I i=0;i<=P/2;i++)sq[f(i*i)]=i;
 for(I s=1;s<=5;s++){
 I l=s*s,u=inv[2*s*s*s];
 I tests=0,hits=0,skips=0;
 #pragma omp parallel for reduction(+:tests,hits,skips) num_threads(8) schedule(dynamic)
 for(I a=1;a<=14;a++)for(I b=-22;b<=22;b++)
 for(I p=-28;p<=28;p++)for(I q=-28;q<=28;q++){
   I h=f(u*3*l*l*p),i=f(u*(3*l*l*q+a*a*a)),j=f(u*(3*l*p*p+3*a*a*b-h*h)),jr=f(u*3*l*l);
   I ar=f(6*l*q-2*i*jr),ad=f(6*a*b);
   for(I c=-40;c<=40;c++){
     tests++;
     I k=f(u*(6*l*p*q+3*a*a*c+3*a*b*b-2*h*i));
     I e=f(3*p*p*q+3*a*c*c+3*b*b*c-2*h*k-2*i*j);
     if(!ar&&!ad){skips+=!e;continue;}
     I r0=0,d0=0,r1=0,d1=0;
     if(ad){d0=f(-e*inv[ad]);d1=f(-ar*inv[ad]);r1=1;}
     else{r0=f(-e*inv[ar]);d1=1;}
     I j0=f(j+jr*r0),j1=f(jr*r1);
     I v0=f(u*(p*p*p+3*l*q*q+6*l*p*r0+3*a*a*d0+6*a*b*c+b*b*b-2*h*j0-i*i));
     I v1=f(u*(6*l*p*r1+3*a*a*d1-2*h*j1));
     I A=f(3*l*r1*r1-j1*j1);
     I B=f(6*l*r0*r1+3*p*p*r1+(6*a*c+3*b*b)*d1-2*h*v1-2*j0*j1);
     I C=f(3*l*r0*r0+3*p*p*r0+3*p*q*q+(6*a*c+3*b*b)*d0+3*b*c*c-2*h*v0-2*i*k-j0*j0);
     auto check=[&](I t){
       I r=f(r0+r1*t),d=f(d0+d1*t),v=f(v0+v1*t),w=f(j0+j1*t);
       if(f(6*p*q*r+q*q*q+3*a*d*d+6*b*c*d+c*c*c-2*i*v-2*w*k))return;
       if(f(3*p*r*r+3*q*q*r+3*b*d*d+3*c*c*d-2*w*v-k*k))return;
       if(!f(3*q*r*r+3*c*d*d-2*k*v))return;
       hits++;
       printf("hit %lld %lld %lld %lld %lld %lld %d %d\n",s,a,b,p,q,c,center(r),center(d));
     };
     if(!A){if(B)check(f(-C*inv[B]));else skips+=!C;continue;}
     I z=sq[f(B*B-4*A*C)]; if(z<0)continue;
     I w=inv[f(2*A)];check(f((-B+z)*w));if(z)check(f((-B-z)*w));
   }
 }
 printf("s=%lld tested=%lld candidates=%lld degenerate=%lld\n",s,tests,hits,skips);fflush(stdout);
 }
}
