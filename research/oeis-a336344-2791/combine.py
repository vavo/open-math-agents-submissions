from residual import *
from pathlib import Path
g=Path('Grid.lean').read_text().splitlines()
with open('Branches.lean','w') as f:
 def emit(s):print(s,file=f)
 emit('import Grid\nimport Initial\nnamespace Families')
 for r in R:
  nm=[f'user{r}b{b}' for b in [8,27,125,343]]
  args=['j % '+next(x for x in g if x.startswith('theorem '+n+' ')).split('admits ')[1].split(' :=')[0].split(' ',1)[1].replace(' [',' ∈ [') for n in nm]
  emit(f'def remaining{r} (j : ℕ) := '+' ∧ '.join(args))
  emit(f'theorem branch{r} (j : ℕ) (h : ¬ Has (base {r} + M*j)) : top ≤ base {r} + M*j ∧ remaining{r} j := by')
  emit(f'  have ge := le_of_not_gt (fun lt => h (starts start{r} j lt))')
  emit('  exact ⟨ge, '+', '.join(n+' j ge h' for n in nm)+'⟩')
 emit('def leftover (r j : ℕ) : Prop := '+' ∨ '.join(f'(r = {r} ∧ remaining{r} j)' for r in R))
 emit(f'theorem nine (r j : ℕ) (hr : r ∈ {R}) (hn : ¬Has (base r+M*j)) : top ≤ base r+M*j ∧ leftover r j := by')
 emit('  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr')
 emit('  rcases hr with '+'|'.join(['rfl']*9))
 for r in R:
  emit(f'  · have b := branch{r} j hn\n    exact ⟨b.1,by simpa [leftover] using b.2⟩')
 emit('#print axioms nine\nend Families')
