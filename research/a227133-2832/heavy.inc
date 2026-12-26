#include <omp.h>
using L=unsigned long long;
L transpose(L a){
 L b=0;
 for(int j=0;j<49;j++)if(a>>j&1)b|=1ULL<<(j/7+7*(j%7));
 return b;
}
int main(){
 dense::build();
 auto &A=dense::pool[32],&B=dense::pool[31];
 assert(A.size()==64&&B.size()==14216);
 for(int where:{3,2}){
  long long total=0,done=0,counted=0;
  #pragma omp parallel for num_threads(6) schedule(dynamic,1) reduction(+:total,done,counted)
  for(int i=0;i<64;i++){
   long long visits=0;int instances=0;
   for(int j=0;j<int(B.size());j++){
    L a=A[i],b=B[j];
    if(where==3){
     L u=transpose(a),v=transpose(b);
     if(u<a || (a==u && v<b))continue;
     counted+=(a==u && b==v)?1:2;
    }else counted++;
    string s(196,'0');
    for(int k=0;k<49;k++){
     int p=28*(k/7)+2*(k%7);
     if(a>>k&1)s[p]='1';
     if(b>>k&1)s[p+(where==3?15:14)]='1';
    }
    Solver w;w.cap=100000000;w.make(s,where);
    if(w.search(all,all,48)){
     for(int k=0;k<49;k++){
      int p=28*(k/7)+2*(k%7);
      if(w.solution>>k&1)s[p+1]='1';
      if(w.solution>>(k+49)&1)s[p+(where==3?14:15)]='1';
     }
     printf("WIN %d %d %d %s\n",where,i,j,s.c_str());fflush(stdout);exit(0);
    }
    assert(!w.hit);
    visits+=w.calls;instances++;
   }
   total+=visits;done+=instances;
   printf("B %d %d %d %lld\n",where,i,instances,visits);fflush(stdout);
  }
  printf("R %d %lld %lld %lld\n",where,done,counted,total);fflush(stdout);
  assert(counted==64*14216);
 }
}
