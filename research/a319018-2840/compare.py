from offspring import *
for q in (16,32,64,128):
 b=actual(8*q)
 U=record(b,q,q//2)
 V=record(b,3*q,q//2)
 W=record(b,7*q,q//2)
 def delta(a,b):
  diff=sorted(a^b)
  print(len(diff),diff[:4],diff[-4:])
 print('corner',q)
 delta(U[2*q,q],V[6*q,3*q])
 delta(V[6*q,3*q],W[14*q,7*q])
 print('axial')
 delta({(i,u,-v)for i,u,v in V[6*q,q]},W[14*q,3*q])
 print('diag')
 delta(V[5*q,4*q],W[13*q,8*q])
 delta({(i,v,u)for i,u,v in V[5*q,4*q]},W[12*q,9*q])
