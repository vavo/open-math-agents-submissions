import Chamber
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat

namespace PrimeWalk

theorem existsStable {n : ℕ} (s : Finset ℕ) (bd : ∀ v ∈ s, 0 < v ∧ v ≤ n) :
    ∃ m, Stable (↑s) m := by
  suffices ∀ k, ∀ t : Finset ℕ, t.card < k → (∀ v ∈ t, 0 < v ∧ v ≤ n) →
      ∃ m, Stable (↑t) m from this _ s (Nat.lt_succ_self _) bd
  intro k
  induction k with
  | zero => intro t lt;omega
  | succ k ih =>
    intro t lt b
    let E := {p : ℕ | ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ (x+y).Prime ∧ x+y=p}
    by_cases e : E.Nonempty
    · have ub : BddAbove E := by
        refine ⟨2*n,?_⟩
        rintro _ ⟨x,hx,y,hy,_,_,rfl⟩
        have := b x hx
        have := b y hy
        omega
      obtain ⟨x,hx,y,hy,d,p,eq⟩ := Nat.sSup_mem e ub
      have top {u v : ℕ} (hu : u ∈ t) (hv : v ∈ t) (ne : u ≠ v) (pr : (u+v).Prime) :
          u+v ≤ x+y := by
        rw [eq]
        exact le_csSup ub (show u+v ∈ E from ⟨u,hu,v,hv,ne,pr,rfl⟩)
      let r := (t.erase x).erase y
      have small : r.card < k :=
        lt_of_le_of_lt (Finset.card_le_card (Finset.erase_subset _ _))
          (lt_of_lt_of_le (Finset.card_erase_lt_of_mem hx) (by omega))
      have sub : r ⊆ t := fun _ hu =>
        (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2
      obtain ⟨m,M⟩ := ih r small fun v hv => b _ (sub hv)
      let f := fun i => if i=x then y else if i=y then x else m i
      have rest {v} (h : v ∈ t) (a : v ≠ x) (c : v ≠ y) : v ∈ r := by
        simp [r,h,a,c]
      have keep {v} (h : v ∈ r) : f v = m v := by
        simp only [r,Finset.mem_erase] at h
        simp [f,h.1,h.2.1]
      refine ⟨f,?_,?_⟩
      · intro u h pos
        by_cases a : u=x
        · subst u
          simp [f,d.symm,hy,p]
        by_cases c : u=y
        · subst u
          have p' : (y+x).Prime := by rwa [Nat.add_comm]
          simp [f,d,d.symm,hx,p']
        have hr := rest h a c
        rw [keep hr] at pos ⊢
        obtain ⟨z,w,g,j⟩ := M.pair hr pos
        exact ⟨sub z,w,g,by rw [keep z,j]⟩
      · intro u v hu hv ne pr less
        have cap := top hu hv ne pr
        unfold f at less ⊢
        split_ifs at less ⊢ <;> first | omega | exact M.prefer (rest hu (by omega) (by omega)) (rest hv (by omega) (by omega)) ne pr less
    · refine ⟨fun _ => 0,?_,?_⟩
      · intro _ _ h;exact False.elim (Nat.lt_irrefl _ h)
      · intro u v hu hv ne p _
        exact False.elim (e ⟨u+v,u,hu,v,hv,ne,p,rfl⟩)
end PrimeWalk
#print axioms PrimeWalk.existsStable
