#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using W=uint64_t;
using I=__int128;
constexpr int X=1000000,M=2048,L=11;
const int mods[L]={24,5,7,11,13,17,19,23,29,31,37};
W P[X+1];bool prime[X+1];
using Mask=array<W,M/64>;
vector<vector<int>> by[L];
int key[L][X+1];
bool square(W x){W r=sqrt(double(x));return r*r==x;}
int main(){
 double start=omp_get_wtime();
 for(W p=2;p<=X;p++)if(!P[p]){
   prime[p]=true;
   for(W i=p;i<=X;i+=p)
     for(W a=i;a%p==0;a/=p)P[i]+=p*p;
 }
 // Precompute feasible (g,P(g)) residues for each (h,P(h)) residue.
 for(int i=0;i<L;i++){
   int m=mods[i];
   by[i].resize(m*m);
   for(W u=2;u<=X;u++)key[i][u]=u%m*m+P[u]%m;
   for(int h=0;h<m;h++)for(int g=0;g<m;g++)
   for(int p=1;p<m;p++)if(gcd(p,m)==1)
   for(int q=1;q<m;q++)if(gcd(q,m)==1){
     int B=(h*q+m*m-p*p)%m,C=(g*p+m*m-q*q)%m;
     by[i][h*m+C].push_back(g*m+B);
   }
   for(auto &a:by[i]){sort(a.begin(),a.end());a.erase(unique(a.begin(),a.end()),a.end());}
 }
 W tested=0,roots=0,cycles=0;
 #pragma omp parallel for schedule(dynamic) num_threads(12) reduction(+:tested,roots,cycles)
 for(int base=2;base<=X;base+=M){
   // Symmetry allows g<=h. Then p^3<=gh^2 and q^3<=hg^2.
   if(W(base+M)*(base+M)<(1ull<<32))continue;
   vector<Mask> table[L];
   for(int i=0;i<L;i++){
     int m=mods[i];table[i].resize(m*m);
     for(int h=base;h<=X && h<base+M;h++){
       int d=h-base;
       for(int a:by[i][key[i][h]])table[i][a][d/64]|=1ull<<(d%64);
     }
   }
   for(int g=2;g<=X && g<base+M;g++){
     const W B=P[g];
     const W *s[L];
     for(int i=0;i<L;i++)s[i]=table[i][key[i][g]].data();
     for(int w=0;w<M/64;w++){
       W bits=s[0][w]&s[1][w]&s[2][w]&s[3][w];
       if(!bits)continue;
       bits&=s[4][w]&s[5][w]&s[6][w]&s[7][w];
       if(!bits)continue;
       bits&=s[8][w]&s[9][w]&s[10][w];
       for(;bits;bits&=bits-1){
         W h=base+w*64+__builtin_ctzll(bits);
         if(h<W(g))continue;
         ++tested;
         W C=P[h],hh=h*h;
         auto f=[&](W p)->I{W m=p*p+B;return I(m)*m+I(hh)*C-I(hh)*g*p;};
         auto check=[&](W p){
           if(f(p)!=0)return;
           ++roots;
           W m=p*p+B,n=g*p;
           if(m%h || m/h>X || !prime[p] || !prime[m/h] || n==m || square(m) || square(n))return;
           assert((m/h)*(m/h)+C==n);
           ++cycles;
           #pragma omp critical
           cout<<"cycle "<<g<<" "<<p<<" "<<h<<" "<<m/h<<" "<<n<<" "<<m<<endl;
         };
         W a=1,b=h;
         while(a<b){W t=(a+b)/2;if(f(t+1)>=f(t))b=t;else a=t+1;}
         if(f(a)>0)continue;
         W low=1,high=a;
         while(low<high){W t=(low+high)/2;if(f(t)<=0)high=t;else low=t+1;}
         check(low);
         low=a;high=h;
         while(low<high){W t=(low+high+1)/2;if(f(t)<=0)low=t;else high=t-1;}
         check(low);
       }
     }
   }
 }
 cerr<<"survivors "<<tested<<" root checks "<<roots<<" cycles "<<cycles<<" seconds "<<omp_get_wtime()-start<<endl;
}
