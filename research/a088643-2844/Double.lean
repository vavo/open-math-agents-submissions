import Orbit
open OMA.S_oeis_a088643 (row next build)
open OMA.R_oeis_a088643_R3
namespace Orbit

lemma char {a b i z : ℕ} (ha : 4*i < a) :
    Used a b i z ↔ (a-4*i < z ∧ z ≤ a ∧ z%4=a%4) ∨
      (b ≤ z ∧ z < b+4*i ∧ z%4=b%4) := by
  constructor
  · rintro ⟨j,h,e⟩
    omega
  · rintro (l|r)
    · exact ⟨(a-z)/4,by omega,Or.inl (by omega)⟩
    · exact ⟨(z-b)/4,by omega,Or.inr (by omega)⟩

theorem double {n h k p : ℕ} (hn : n=h+4*k+2) (hh : 4 ≤ h) (hk : 0 < k)
    (eq : p=n+h+1) (hp : p.Prime) (hq : (p-4).Prime) (ht : (p-6).Prime)
    (no : ¬ (p-2).Prime) (cap : ∀ q, q.Prime → q < 2*n → q ≤ p) :
    Hit n (4*k+3) (h-1) (fun z => (h < z ∧ z ≤ n) ∨ z=h-2) := by
  have odd : p%2=1 := by omega
  have gap : ∀ q, q.Prime → q < p → q ≤ p-4 := by
    intro q pr lt
    have := pr.eq_two_or_odd
    have ne : q ≠ p-2 := fun e => no (e ▸ pr)
    omega
  have start : Hit n 0 n (fun _ => False) := ⟨[],rfl,by simp⟩
  have first := walk (p:=p) (b:=h+1) start (by omega) odd hp hq cap gap le_rfl
    (by omega) (k+1) (by omega) (by omega) (by simp)
  have hit : Hit n (2*k+2) (h-2) (fun z => Used n (h+1) (k+1) z) := by
    rw [show n-4*(k+1)=h-2 by omega] at first
    apply same first (by omega)
    simp
  have c1 (z) := char (b:=h+1) (z:=z) (by omega : 4*(k+1)<n)
  have next := advance (y:=n-3) hit (by omega) (by omega)
    (by rw [c1];omega) (by omega) (by rwa [show n-3+(h-2)=p-6 by omega]) (by
      intro z l u pr
      have := pr.eq_two_or_odd
      left; rw [c1]; omega)
  have second := walk (p:=p) (b:=h+4) next (by omega) odd hp hq cap gap (by omega)
    (by omega) k (by omega) (by omega) (by intro t l;rw [c1,c1];omega)
  rw [show n-3-4*k=h-1 by omega] at second
  apply same second (by omega)
  intro z
  rw [c1,char (by omega : 4*k < n-3)]
  omega
end Orbit
#print axioms Orbit.double
