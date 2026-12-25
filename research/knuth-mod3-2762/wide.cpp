#include <algorithm>
#include <array>
#include <random>
#include <iostream>
#include <sstream>
#include <omp.h>
using namespace std;
using U=__uint128_t;
struct Gate {int a,b,f;};
struct Search {
 mt19937 rng;
 int rnd(int m){return rng()%m;}
 int n,k,best=150,bt=70;
 U t,mask,vals[32];Gate v[32],sol[32];
 U apply(U a,U b,int f){
  if(f==4)return a^b;
  return ((f&1)?~a:a)&((f&2)?~b:b);
 }
 Gate fresh(int i){int a=rnd(i),b=rnd(i-1);return {a,b+(b>=a),rnd(5)};}
 int eval(){
  for(int i=n;i<n+k-1;i++){
   auto [a,b,f]=v[i];vals[i]=apply(vals[a],vals[b],f);
  }
  int r=150;
  int j=n+k-1;
  U a=vals[j-1];
  for(int i=0;i<j-1;i++){
   U b=vals[i];
   for(int f=0;f<5;f++){
    U y=apply(a,b,f);
    int z=__builtin_popcountll((y^t)&mask)+__builtin_popcountll(((y^t)&mask)>>64);
    int d=min(z,bt-z);
    if(d<r){v[j]={j-1,i,f};r=d;}
   }
  }
  return r;
 }
 string dump(){
  ostringstream o;
  for(int i=n;i<n+k;i++)o<<sol[i].a<<","<<sol[i].b<<","<<sol[i].f<<" ";
  return o.str();
 }
 void run(int h,int r,int budget,int seed,double secs){
  rng.seed(seed);n=7;k=budget;t=0;mask=0;
  int row=0;
  // h=0 three half-adders and one raw input; h=1
  // replace one half-adder by a 4-gate 3-input encoder.
  for(int s=0;s<128;s++){
   int w=s>>6;bool ok=true;
   for(int j=0;j<3;j++){
    int p=s>>(2*j)&3;
    if(j<h)w+=(p&1)?0:1+(p>>1);
    else{w+=p;if(p==3)ok=false;}
   }
   if(!ok)continue;
   for(int i=0;i<n;i++)if((s>>i)&1)vals[i]|=U(1)<<row;
   if(w%3==r)t|=U(1)<<row;
   mask|=U(1)<<row++;
  }
  if(row>128)abort();bt=row;
  double start=omp_get_wtime();
  long long count=0;
  while(omp_get_wtime()-start<secs){
   for(int i=n;i<n+k-1;i++)v[i]=fresh(i);
   if(best<9&&rnd(2))copy(sol+n,sol+n+k,v+n);
   int d=eval();
   for(int q=0;q<50000;q++){
    int i=n+rnd(k-1);auto prev=v[i];int z=rnd(10);
    if(z<3)v[i].a=rnd(i);
    else if(z<6)v[i].b=rnd(i);
    else if(z<8)v[i].f=rnd(5);
    else v[i]=fresh(i);
    int e=eval();count++;
    if(e<best){
     copy(v+n,v+n+k,sol+n);best=e;
     if(e<=1){
      #pragma omp critical
      cout<<"close "<<h<<" "<<r<<" "<<budget<<" "<<e<<" "<<count<<" "<<dump()<<endl;
     }
     if(!e)return;
    }
    int delta=e-d;
    if(delta<=0||((rng()&65535)<65536*exp(-delta/(1.45-1.31*(q%10000)/10000.))))d=e;
    else v[i]=prev;
   }
  }
  #pragma omp critical
  cout<<"end "<<h<<" "<<r<<" "<<budget<<" "<<best<<" "<<count<<" "<<dump()<<endl;
 }
};
int main(){
 int tasks[6][3]={{0,0,9},{0,2,8},{1,0,10},{1,1,9},{0,0,9},{1,0,10}};
 #pragma omp parallel for num_threads(6)
 for(int i=0;i<6;i++){
  Search s{};s.run(tasks[i][0],tasks[i][1],tasks[i][2],979131+i,105);
 }
}
