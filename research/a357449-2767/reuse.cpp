#include<bits/stdc++.h>
using namespace std;
using W=uint64_t;
const int K=24, N=1<<K;
W used[N/64+3],seen[N/64+3];
int age[N],first[N];
int M=0,m=1,suffix=0;
void setbit(W *a,int x){a[x>>6]|=W(1)<<(x&63);}
bool has(W *a,int x){return (a[x>>6]>>(x&63))&1;}
int nextfree(int start){
 int o=M&63;
 for(int j=start>>6;j<(N-M)/64;j++){
   int u=j+(M>>6);
   W f=seen[u]>>o;
   if(o)f|=seen[u+1]<<(64-o);
   W a=~(used[j]|f);
   if(j==start/64)a&=~W(0)<<(start&63);
   if(a)return 64*j+__builtin_ctzll(a);
 }
 return -1;
}
void append(int x,int n){
 setbit(used,x);
 for(int b=x?31-__builtin_clz(x):0;b>=0;b--){
   suffix=(2*suffix+((x>>b)&1))&(N-1);
   for(int z=suffix;z;z^=1<<(31-__builtin_clz(z))){
    if(!has(seen,z))first[z]=n;
    setbit(seen,z);
   }
 }
}
int startAt[N],hit[129],both[129],dx[129],cnt[129],jumped[129];
int main(){
 append(0,0);
 int cursor=1,old=0,record=0,expo=1,fix=0,small=0,usedoff=0,filled=0,maximum=0;
 long long miss=0;
 for(int n=1;n<=3000000;n++){
   int x=nextfree(cursor);if(x<0)break;
   if(x+M<N&&!startAt[x+M])startAt[x+M]=n;
   if(n<=80)cout<<x<<' ';
   if(n==80)cout<<endl;
   fix+=x==n;
   if(x==m){
    if(n>=100&& (x*4<n||x==1||x>maximum*2)){
     cout<<"least "<<n<<" "<<x<<" M "<<M<<" priorM "<<old<<" old offset "<<M-old+x<<" first gap "<<n-record<<endl;
     maximum=max(maximum,x);
    }
    small++;
   }
   bool change=x>M;
   if(change){
    old=M;M=x;record=n;
    if(M>=N/2)break;
    if(m<x&&!has(seen,M+m)){
     assert(has(used,M-old+m)||M-old+m>=M);
     usedoff++;
    }
   }
   append(x,n);age[x]=n;
   if(change){
     for(int j=1;j<=128;j++){
       int t=M+j;
       if(!has(seen,t)){
         hit[j]++;if(startAt[t]&&startAt[t]<n)both[j]++;
         if(!has(seen,2*t)&&!has(seen,2*t+1))dx[j]++;
       }
       if(startAt[t]&&startAt[t]<n)cnt[j]++;
       if(j<=M-old&&M-j>0&&startAt[M-j]&&!has(seen,M-j))jumped[j]++;
     }
   }
   if(change&&m<x&&first[M+m]==n)filled++;
   while(has(used,m))m++;
   cursor=change?m:x+1;
   miss=max(miss,(long long)n/m);
   if(M>=expo){
    cout<<"cross "<<expo<<" n "<<n<<" old "<<old<<" M "<<M<<" m "<<m<<" fix "<<fix<<" least "<<small<<" open "<<usedoff<<" filled "<<filled<<" maxratio "<<miss<<endl;
    expo*=2;
   }
   if(n==99999)cout<<"fixed "<<fix<<endl;
   if(n%250000==0)cout<<"progress "<<n<<" "<<m<<" "<<M<<endl;
 }
for(int j=1;j<=128;j++)cout<<"event "<<j<<" "<<hit[j]<<" "<<both[j]<<" "<<cnt[j]<<" "<<jumped[j]<<endl;
}
