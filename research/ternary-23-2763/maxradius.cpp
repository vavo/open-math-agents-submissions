#define LIB
#include "quotient.cpp"
int main(){
 prep();
 int i,u,v,last=-1,n=0;
 vector<unsigned char> d(N);
 while(scanf("%d%d%d",&i,&u,&v)==3){
  if(v==0)continue;
  if(i!=last){init(i);last=i;}
  for(int x=0;x<N;x++)d[x]=min<int>(dista[x],1+min(dista[sum(x,u)],dista[minus3(x,u)]));
  int radius=0;
  for(int x=0;x<N;x++){
   if(d[x]<=radius)continue;
   int m=min<int>(d[x],1+min(d[sum(x,v)],d[minus3(x,v)]));
   radius=max(radius,m);
  }
  printf("%d %d %d %d\n",i,u,v,radius);assert(radius==9);n++;
 }
 assert(n==40);
}
