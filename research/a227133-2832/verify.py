import json,sys
def squares(S):
 return [(x,y,d) for x,y in S for d in range(1,14-max(x,y)) if {(x+d,y),(x,y+d),(x+d,y+d)}<=S]
if __name__=='__main__':
 a=json.load(open(sys.argv[1]))['points']
 S={tuple(p) for p in a}
 assert len(a)==len(S) and all(0<=min(p)<=max(p)<14 for p in S)
 assert not squares(S)
 print(len(S),'verified')
 for y in range(14):print(''.join('#' if (x,y)in S else '.' for x in range(14)))
 print('one replacement',sum(len(squares(S|{(i,j)}))==1 for i in range(14)for j in range(14)))
