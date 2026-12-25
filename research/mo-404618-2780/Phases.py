from pathlib import Path
def move(g,a):
 x,y,d=a
 d=(d+1+2*((x,y) in g))%4
 g.symmetric_difference_update([(x,y)])
 return (x+[0,1,0,-1][d],y+[1,0,-1,0][d],d)
def check(x,k,d):
 g=set()
 a,b=(0,0,0),(x,x-d,0)
 z=(52*x+k-11000)//92
 for _ in range(52*x+k+12*z):
  a,b=move(g,a),move(g,b)
 def ix(i,j):
  return (i+2*z+65)+64*(j+2*z+33)
 def pk(u):return 4*ix(*u[:2])+u[2]
 return pk(a),pk(b),sum(1<<ix(i,j) for i,j in g if -65<=i+2*z<=-2 and -32<=j+2*z<=10)
out='''import Core
open Function OMA.S_mo_404618
namespace OMA.Chase
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
'''
cases=[]
for l in Path('receipt3').read_text().splitlines():
 if ' ex ' not in l:continue
 phase,x,_,_,_,_,n=map(int,l.split()[:7])
 a,b,g=check(x-782,10178,-15)
 assert (52*(x-782)+10178)%92==phase and (a,b,g)==check(x-736,10178,-15)
 cases.append(phase)
 out+=f'''def w{phase} : ℕ := {hex(g)}
theorem hit{phase} : run meetB {n+1} {a} {b} w{phase} = true := by decide +kernel
def view{phase} (s : Configuration) : Prop := ∃ o, Rep2 o {a} {b} w{phase} s
'''
assert len(cases)==20
out+='\ndef Entry (s : Configuration) : Prop :=\n  '+' ∨\n  '.join('view%d s'%c for c in cases)+'''
theorem finish {p q : Cell} (hx : Odd (p.1 - q.1).natAbs) (hy : Even (p.2 - q.2).natAbs)
    {t : ℕ} (h : Entry (step^[t] (initial p q))) : Claim p q := by
  rcases h with '''+' | '.join(['⟨o, r⟩']*len(cases))+'\n'
for c in cases:out+=f'  · exact chase hx hy r hit{c}\n'
Path('Phases.lean').write_text(out+'#print axioms finish\nend OMA.Chase\n')
