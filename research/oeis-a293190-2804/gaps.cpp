#include <algorithm>
#include <cmath>
#include <iostream>
#include <vector>
#include <omp.h>
using namespace std;
using U=unsigned long long;
using N=__uint128_t;
constexpr int L=4096;
constexpr U B=1ULL<<35;
constexpr N maxpower=N(B)*B*B;
struct Power {N n; U b; int e;};
N sq(U a){return N(a)*a;}
N cb(U a){return sq(a)*a;}
void paircheck(Power a,Power b){
 if(a.n>b.n)swap(a,b);
 if(a.n==b.n || b.n>maxpower || b.n-a.n>L)return;
 #pragma omp critical
 cout<<"gap "<<a.b<<" "<<a.e<<" "<<b.b<<" "<<b.e<<" "<<U(b.n-a.n)<<"\n";
}
void nearSquare(Power a){
 U s=sqrt(double(a.n));
 while(sq(s)>a.n)--s;
 while(sq(s+1)<=a.n)++s;
 paircheck(a,{sq(s),s,2});
 paircheck(a,{sq(s+1),s+1,2});
}
void nearCube(Power a){
 U s=cbrt(double(a.n));
 while(cb(s)>a.n)--s;
 while(cb(s+1)<=a.n)++s;
 paircheck(a,{cb(s),s,3});
 paircheck(a,{cb(s+1),s+1,3});
}
int main(){
 double t=omp_get_wtime();
 cout<<"limit 2^105 gap "<<L<<"\n";
 for(U s=1;2*s+1<=L;s++)paircheck({sq(s),s,2},{sq(s+1),s+1,2});
 for(U s=1;cb(s+1)-cb(s)<=L;s++)paircheck({cb(s),s,3},{cb(s+1),s+1,3});
 vector<Power> high;
 for(U a=2;N(a)*sq(a)*sq(a)<=maxpower;a++){
   for(N n=N(a)*sq(a)*sq(a), e=5;;e+=2){
     Power p{n,a,int(e)};
     high.push_back(p);
     nearSquare(p);
     nearCube(p);
     if(n>maxpower/sq(a))break;
     n*=sq(a);
   }
 }
 sort(high.begin(),high.end(),[](auto a,auto b){return a.n<b.n;});
 for(size_t i=1;i<high.size();i++)paircheck(high[i-1],high[i]);
 cout<<"higher "<<high.size()<<" elapsed "<<omp_get_wtime()-t<<endl;
 for(U lo=1;lo<=B;lo+=(1ULL<<31)){
   #pragma omp parallel for num_threads(8) schedule(static)
   for(U i=lo;i<lo+(1ULL<<31);++i)nearSquare({cb(i),i,3});
   cout<<"cubes "<<lo+(1ULL<<31)-1<<" elapsed "<<omp_get_wtime()-t<<endl;
 }
}
