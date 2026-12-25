#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using U=uint32_t;
using W=uint64_t;
constexpr W M=1ull<<32, B=1<<19;
U *T;
vector<U> primes;
bool prime(W p){
 if(p<2)return false;
 for(U a:primes){if(W(a)*a>p)return true;if(p%a==0)return false;}
 return true;
}
double start;
void report(const char *s){cerr<<s<<" at "<<omp_get_wtime()-start<<"s"<<endl;}
int main(){
 start=omp_get_wtime();
 for(U i=2;i<65536;i++)if(prime(i))primes.push_back(i);
 T=new U[M];
 T[0]=T[1]=0;
 // Sum saturated at 2^32, stored as zero at and above saturation.
 auto block=[](W l,W h){
   static thread_local U d[B];
   fill(d,d+h-l,0);
   for(U p:primes){
     if(p==2)continue;
     if(W(p)*p>=h)break;
     W i=max(W(p)*p,((l+p-1)/p)*p);
     if(!(i&1))i+=p;
     for(;i<h;i+=2*p)d[i-l]=p;
   }
   for(W i=l;i<h;i++){
     U a=(i&1)?d[i-l]:2;
     if(!a||i==2)T[i]=i<65536?i*i:0;
     else{
       U v=T[i/a];
       T[i]=(v && v<=UINT32_MAX-a*a)?v+a*a:0;
     }
   }
 };
 block(2,B);
 for(W l=B;l<M;l*=2){
   #pragma omp parallel for num_threads(10) schedule(dynamic)
   for(W j=l;j<2*l;j+=B)block(j,j+B);
   cerr<<2*l<<" ";report("sieved");
 }
 W square=0,inside=0;
 #pragma omp parallel for num_threads(10) reduction(+:square,inside)
 for(W i=2;i<M;i++){
   U v=T[i]; if(!v)continue;
   U r=sqrt(double(v));
   if(r*r==v){v=r;square++;}
   T[i]=v==i?0:v;
   inside+=T[i]!=0;
 }
 cerr<<"inside nonfixed "<<inside<<" below-limit squares "<<square<<endl;
 // P(n)>=2^32 implies largest prime p>32768. Otherwise at most two
 // factors exceed 1625, and there are at most 31 factors in all.
 // With n=g*p and g>1 enumerate P(g)=(r-p)(r+p) for square returns.
 W returns=0;
 for(U g=2;g<131072;g++){
   W x=g,s=0;
   for(U a:primes){
     if(W(a)*a>x)break;
     while(x%a==0){s+=W(a)*a;x/=a;}
   }
   if(x>1)s+=x*x;
   for(W d=1;d*(d+65536)<s;d++){
     if(s%d)continue;
     W e=s/d;
     if((e-d)&1)continue;
     W p=(e-d)/2,r=p+d;
     if(p*g>=M||r<65536||!prime(p))continue;
     assert(T[p*g]==0 || T[p*g]==r);
     if(!T[p*g])returns++;
     T[p*g]=r;
   }
 }
 cerr<<"restored "<<returns<<endl;
 report("graph ready");
 // Remove each traversed edge immediately, retaining a trace for repeats.
 vector<U> path;W maxlen=0,cycles=0,visited=0;
 for(W i=2;i<M;i++){
   if(!T[i])continue;
   path.clear();U a=i;
   while(T[a]){path.push_back(a);U b=T[a];T[a]=0;a=b;}
   visited+=path.size();maxlen=max<W>(maxlen,path.size());
   if(a>=i){
     auto k=find(path.begin(),path.end(),a);
     if(k!=path.end()){
       cout<<"cycle";for(;k!=path.end();k++)cout<<" "<<*k;
       cout<<endl;cycles++;
     }
   }
 }
 assert(visited==inside+returns);
 cerr<<"visited "<<visited<<" max fresh segment "<<maxlen<<" cycles "<<cycles<<endl;
 report("done");
}
