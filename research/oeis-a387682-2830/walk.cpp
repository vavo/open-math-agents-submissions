#include <algorithm>
#include <cstdio>
#include <numeric>
#include <vector>
#include <unordered_map>
#include <unordered_set>
using namespace std;
using U=unsigned long long;
const int N=1500000,L=4*N+200;
int sp[L],ptr[L],small[1<<10];
bool seen[L],intro[L],stand[L];
unordered_map<U,U> large;
unordered_set<U> big;
int last[L],freq[L];
const int primes[]={2,3,5,7,11,13,17,19,23,29};
bool used(U n){return n<L?seen[n]:big.count(n)!=0;}
U novel(U k){
 if(k<L){
   int &i=ptr[k];if(!i)i=1;
   while(used(k*i))++i;
   return k*i;
 }
 auto &v=large[k];if(!v)v=k;
 while(used(v))v+=k;
 return v;
}
vector<int> fac(U n){
 vector<int> r;
 if(n>=L){
  for(U p=2;p*p<=n && n>=L;p++)if(n%p==0){r.push_back(p);while(n%p==0)n/=p;}
 }
 if(n>=L){printf("out of range %llu\n",n);exit(1);}
 while(n>1){int p=sp[n];r.push_back(p);while(n%p==0)n/=p;}
 return r;
}
int main(){
 for(int p=2;p<L;p++)if(!sp[p])for(int i=p;i<L;i+=p)if(!sp[i])sp[i]=p;
 int missing=1,fresh=2,multi=0,desc=0,first=2;
 U x=1,y=2;vector<int>a,b{2};
 seen[1]=seen[2]=stand[2]=intro[2]=true;
 for(int i=3;i<=N;i++){
  U z=4;
  if(i>3 && x<y){
   z=~0ULL;
   for(U p:a)for(U q:b)z=min(z,novel(p==q?p:p*q));
  }
  if(x>y){
   desc++;
   int m=0;
   for(int j=0;j<10;j++)if(x%primes[j]==0 || y%primes[j]==0)m|=1<<j;
   int &s=small[m];if(s<missing)s=missing;
   while(used(s)||gcd((U)s,x)!=1||gcd((U)s,y)!=1){
     bool block=used(s);
     for(int j=0;j<10&&!block;j++)if((m>>j&1)&&s%primes[j]==0)block=true;
     if(!block)break;
     ++s;
   }
   z=s;
   while(used(z)||gcd(z,x)!=1||gcd(z,y)!=1)z++;
  }
  if(used(z)){printf("duplicate %d %llu\n",i,z);return 1;}
  if(i<=10000)printf("T %d %llu\n",i,z);
  if(z<L)seen[z]=true;else big.insert(z);
  auto c=fac(z);
  while(fresh<L&&(sp[fresh]!=fresh||intro[fresh]))fresh++;
  for(int p:c)if(!intro[p]){
   if(p!=fresh){printf("order error %d %d %d\n",i,p,fresh);return 1;}
   intro[p]=true;
   if(z!=p&&++multi<=12)printf("M %d %d %llu %llu %llu\n",i,p,x,y,z);
  }
  if(z<L && sp[z]==z)stand[z]=true;
  if(y<z)for(int p:b)if(z%p==0){last[p]=i;freq[p]++;}
  while(missing<L&&seen[missing])missing++;
  while(first<L&&(sp[first]!=first||stand[first]))first++;
  if(i%100000==0||i==10000){
   printf("R %d %d %d %d %d %d",i,missing,first,fresh,desc,multi);
   for(int p:primes)printf(" %d:%d:%d",p,freq[p],last[p]);
   puts("");fflush(stdout);
  }
  x=y;y=z;a=b;b=c;
 }
}
