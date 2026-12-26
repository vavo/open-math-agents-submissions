import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Basic

namespace PrimeWalk

/-- Zero denotes an unmatched vertex. A blocking edge has both endpoints
strictly larger than the other endpoint's present partner. -/
structure Stable (S : Set ℕ) (m : ℕ → ℕ) : Prop where
  pair : ∀ {u}, u ∈ S → 0 < m u →
    m u ∈ S ∧ m u ≠ u ∧ (u + m u).Prime ∧ m (m u) = u
  prefer : ∀ {u v}, u ∈ S → v ∈ S → u ≠ v → (u+v).Prime → m u < v → u ≤ m v

/-- Start at a vertex whose partner has decreased. Follow old edges and
new edges in turn until reaching the removed vertex. -/
inductive Chase (a b : ℕ → ℕ) (x : ℕ) : ℕ → Prop
  | stop {u} : a u = x → Chase a b x u
  | step {u} : u < b (a u) → a u < a (b (a u)) →
      Chase a b x (b (a u)) → Chase a b x u

theorem trace {S : Set ℕ} {x n u : ℕ} {a b : ℕ → ℕ}
    (A : Stable S a) (B : Stable {v | v ∈ S ∧ v ≠ x} b)
    (bound : ∀ v ∈ S, 0 < v ∧ v ≤ n) (hu : u ∈ S) (ne : u ≠ x) (h : b u < a u) :
    Chase a b x u ∧ a u ≤ x ∧ u ≤ a x ∧ u % 2 ≠ x % 2 := by
  suffices ∀ k u, n-u ≤ k → u ∈ S → u ≠ x → b u < a u →
      Chase a b x u ∧ a u ≤ x ∧ u ≤ a x ∧ u % 2 ≠ x % 2 from this _ u le_rfl hu ne h
  intro k
  induction k with
  | zero | succ =>
    intro u budget mem diff drop
    obtain ⟨av,dv,pv,back⟩ := A.pair mem (show 0 < a u by omega)
    have par := pv.eq_two_or_odd
    have pu := bound _ mem
    by_cases last : a u = x
    · exact ⟨.stop last,last.le,by rw [← last,back],by omega⟩
    have inc := B.prefer (u:=u) (v:=a u) ⟨mem,diff⟩ ⟨av,last⟩ (Ne.symm dv) pv drop
    have pos : 0 < b (a u) := by
      have := bound _ mem
      omega
    obtain ⟨⟨bw,nb⟩,dw,pw,back'⟩ := B.pair (u:=a u) ⟨av,last⟩ pos
    have rise : u < b (a u) := by
      have : b (a u) ≠ u := fun e => (by rw [e] at back';omega)
      omega
    have above := A.prefer av bw (Ne.symm dw) pw (by omega)
    have rise' : a u < a (b (a u)) := by
      obtain ⟨_,_,_,bp⟩ := A.pair bw (show 0 < a (b (a u)) by omega)
      have : a (b (a u)) ≠ a u := fun e => (by rw [e] at bp;omega)
      omega
    have cap := bound _ bw
    first
    | omega
    | rename_i k ih
      obtain ⟨chain,a1,a2,opp⟩ := ih _ (by omega) bw nb (by omega)
      have par' := pw.eq_two_or_odd
      exact ⟨.step rise rise' chain,by omega,by omega,by omega⟩

theorem gain {S : Set ℕ} {x n u : ℕ} {a b : ℕ → ℕ}
    (A : Stable S a) (B : Stable {v | v ∈ S ∧ v ≠ x} b)
    (bound : ∀ v ∈ S, 0 < v ∧ v ≤ n) (hu : u ∈ S) (ne : u ≠ x) (h : a u < b u) :
    u < x ∧ b u ≤ a x ∧ u % 2 = x % 2 := by
  obtain ⟨⟨m,g⟩,v,p,r⟩ := B.pair (u:=u) ⟨hu,ne⟩ (by omega)
  have cmp := A.prefer hu m (Ne.symm v) p h
  have pos := bound _ hu
  obtain ⟨_,_,_,f⟩ := A.pair m (by omega)
  have diff : a (b u) ≠ u := by
    intro e
    rw [e] at f
    omega
  obtain ⟨_,l,c,d⟩ := trace A B bound m g (by omega)
  have := p.eq_two_or_odd
  omega

theorem detour {S : Set ℕ} {x n y : ℕ} {a b : ℕ → ℕ}
    (A : Stable S a) (B : Stable {v | v ∈ S ∧ v ≠ x} b)
    (bound : ∀ v ∈ S, 0 < v ∧ v ≤ n)
    (hx : x ∈ S) (hy : y ∈ S) (hne : y ≠ x)
    (edge : (y+x).Prime) (above : a x < y) :
    x < a y ∧ b y = a y := by
  have hp := bound x hx
  have hd := bound y hy
  have low := A.prefer hx hy (Ne.symm hne) (Nat.add_comm y x ▸ edge) above
  obtain ⟨_,_,_,back⟩ := A.pair hy (by omega)
  have neq : a y ≠ x := by
    intro e
    rw [e] at back
    omega
  refine ⟨by omega,?_⟩
  rcases lt_trichotomy (b y) (a y) with l|l|l
  · have := trace A B bound hy hne l
    omega
  · exact l
  · have := gain A B bound hy hne l
    omega

end PrimeWalk
#print axioms PrimeWalk.trace
#print axioms PrimeWalk.gain
#print axioms PrimeWalk.detour
