import json,re,math
from fractions import Fraction
s=json.load(open('prior-fe96070ee3981bc94614'))['lean']
pairs=[(int(a),int(b)) for a,b in re.findall(r'^    ⟨(\d+),(-?\d+),⟨',s,re.M)]
print(len(pairs))
for x,y in [(126,33),(25200,-18300)]:
 t=[(a,b%a) for a,b in pairs if (y-b)%math.gcd(a,x)==0]
 u=sum(Fraction(x,math.lcm(a,x)) for a,b in t)
 print(x,y,len(t),float(u),t[:15],float(1-u))
 print('disjoint filter',next(((k,l) for k in range(1,300) for l in range(k) if all((x*l+y-b)%math.gcd(a,x*k) for a,b in t)),None))
