def rows(n):
 R={n:list(range(1,n+1))}
 for x in range(n-1,0,-1):
  v=[x+1]
  while v[-1]!=n:
   r=R[v[-1]];v.append(r[x%len(r)])
  R[x]=v
 return R
if __name__=='__main__':
 for n in [95,97,99,101,103,105,107,109,111,113,115,117,119,121,123,125,127,129]:
  R=rows(n);print(n,','.join(str(len(R[u])) for u in range(n-1,n-31,-1)))
