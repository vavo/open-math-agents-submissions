exec(open("liftmod.py").read().split('for a,d,k')[0])
for b in [1,3,5,7,9,11,13,15,17,19,21,23]:
 print(b,[j for j in range(12) if all(not back((2**j*b)%1365,1365,h+2,8) for h in range(1,b+1,2) if b%h==0)])
