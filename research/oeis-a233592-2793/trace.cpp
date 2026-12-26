#include <boost/multiprecision/cpp_int.hpp>
#include <cstdio>
#include <iostream>
#include <omp.h>
using namespace boost::multiprecision;
using namespace std;
constexpr int depth=15;
long long runs[depth],traces[depth],hits[depth],integral[depth];
void inspect(long long m,long long d){
 cpp_int u=d,v=m*m,w=2*m*m,D=m;
 long long k=m*m+d;
 for(int i=1;i<depth;i++){
   cpp_int t=(2*v)/u;
   cpp_int b=t+1;
   if(b*(b*u-2*v)>w)b=t;
   if(b*(b*u-2*v)>=w||(b+1)*((b+1)*u-2*v)<=w)abort();
   if(v*v+u*w!=k*D*D)abort();
   #pragma omp atomic
   ++runs[i];
   if(v%D==0){
     #pragma omp atomic
     ++integral[i];
   }
   if(b*u==2*v){
     cpp_int num=b*b*u;
     bool ok=(num%w==0);
     #pragma omp critical
     {
       ++traces[i];
       hits[i]+=ok;
       if(i>=2 && (ok||traces[i]<=5))
        cout<<"TRACE "<<i<<" k="<<k<<" b="<<b<<" norm="<<w<<"/"<<u<<" v="<<v<<"/"<<D<<" q="<<num/w<<" int="<<ok<<endl;
     }
     if(ok)return;
   }
   cpp_int nu=w+b*(2*v-b*u),nv=b*(b*u-v),nw=b*b*u;
   u=nu;v=nv;w=nw;D*=b;
 }
}
int main(){
 #pragma omp parallel for schedule(dynamic,6) num_threads(7)
 for(long long m=1;m<=2000;m++)for(long long d=1;d<=2*m;d++)inspect(m,d);
 for(int i=1;i<depth;i++)cout<<i<<" runs "<<runs[i]<<" traces "<<traces[i]<<" integralV "<<integral[i]<<" hits "<<hits[i]<<endl;
}
