import Tight
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorization.Basic

namespace Slopes
lemma res (n : ℕ) : (n^2%16 = 0 ∧ n%4 = 0) ∨ n^2%16 = 1 ∨ n^2%16 = 4 ∨ n^2%16 = 9 := by
  have f : ∀ m : Fin 16, (m.val^2%16 = 0 ∧ m.val%4 = 0) ∨
      m.val^2%16 = 1 ∨ m.val^2%16 = 4 ∨ m.val^2%16 = 9 := by decide
  have h := f ⟨n%16,by omega⟩
  have e : (n%16)^2%16 = n^2%16 := by rw [Nat.pow_mod n 2 16]
  dsimp only at h
  omega

lemma fourth (n : ℕ) : (n^4%16 = 0 ∧ n%2 = 0) ∨ n^4%16 = 1 := by
  have f : ∀ m : Fin 16, (m.val^4%16 = 0 ∧ m.val%2 = 0) ∨ m.val^4%16 = 1 := by decide
  have h := f ⟨n%16,by omega⟩
  have e : (n%16)^4%16 = n^4%16 := by rw [Nat.pow_mod n 4 16]
  dsimp only at h
  omega

lemma down {x w y z n : ℕ} (eq : x^4+w^2+y^2+z^2=16*n) :
    x%2=0 ∧ w%4=0 ∧ y%4=0 ∧ z%4=0 := by
  have := fourth x
  have rw' := res w
  have ry := res y
  have rz := res z
  omega

lemma cancel {a t : ℕ} (h : a%2 = 1) (e : (a*t)%4 = 0) : t%4 = 0 := by
  rw [Nat.mul_mod] at e
  have r : a%4 = 1 ∨ a%4 = 3 := by omega
  rcases r with d|d <;> rw [d] at e <;> omega

theorem necessary (i : ℕ) {a b x w t : ℕ} (ha : 0 < a) (ht : 0 < t)
    (odd : a%2 = 1 ∨ b%2 = 1)
    (valid : ∃ r : ℕ, a*(a+240*b) = r*r)
    (h : x^4+w^2+(a^2+b^2)*t^2=16^i*27228) : 1954 ≤ a^2+b^2 := by
  induction i generalizing x w t with
  | zero =>
    simp only [pow_zero,one_mul] at h
    exact base ha ht odd valid h
  | succ i ih =>
    have e : x^4+w^2+(a*t)^2+(b*t)^2=16*(16^i*27228) := by
      rw [pow_succ] at h
      linear_combination h
    obtain ⟨dx,dw,dy,dz⟩ := down e
    have dt := odd.elim (fun f => cancel f dy) (fun f => cancel f dz)
    obtain ⟨x',rfl⟩ := Nat.dvd_of_mod_eq_zero dx
    obtain ⟨w',rfl⟩ := Nat.dvd_of_mod_eq_zero dw
    obtain ⟨t',rfl⟩ := Nat.dvd_of_mod_eq_zero dt
    apply ih (x:=x') (w:=w') (t:=t') (by omega)
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16)
    rw [pow_succ] at h
    linear_combination h

theorem attainable (i : ℕ) :
    ∃ x y z w : ℕ, 16^i*27228=x^4+y^2+z^2+w^2 ∧
      0 < y*(y+240*z) ∧ (∃ r : ℕ, y*(y+240*z)=r*r) ∧
      y=27*4^i ∧ z=35*4^i ∧ 27^2+35^2=(1954 : ℕ) := by
  refine ⟨5*2^i,27*4^i,35*4^i,157*4^i,?_,by positivity,⟨477*4^i,by ring⟩,rfl,rfl,rfl⟩
  simp only [mul_pow,← pow_mul, Nat.mul_comm i]
  rw [pow_mul,pow_mul]
  norm_num
  ring
#print axioms necessary
#print axioms attainable

theorem ratio_bound (i : ℕ) {x y z w a b t : ℕ} (rep : 16^i*27228 = x^4+y^2+z^2+w^2)
    (pos : 0 < y*(y+240*z)) (sqv : IsSquare (y*(y+240*z)))
    (cop : Nat.Coprime a b) (ya : y=a*t) (zb : z=b*t) :
    1954 ≤ a^2+b^2 := by
  subst y
  subst z
  have hp := Nat.pos_of_mul_pos_right pos
  have ha := Nat.pos_of_mul_pos_right hp
  have ht := Nat.pos_of_mul_pos_left hp
  obtain ⟨r,e⟩ := sqv
  have eq : t^2*(a*(a+240*b)) = r^2 := by rw [sq r,← e];ring
  have dd : t ∣ r := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    ⟨a*(a+240*b),eq.symm⟩
  obtain ⟨s,rfl⟩ := dd
  apply necessary i (x:=x) (w:=w) ha ht
  · by_contra! bad
    have f := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (show a%2=0 by omega))
      (Nat.dvd_of_mod_eq_zero (show b%2=0 by omega))
    rw [cop.gcd_eq_one] at f
    omega
  · refine ⟨s,Nat.eq_of_mul_eq_mul_left (pow_pos ht 2) ?_⟩
    rw [eq,mul_pow,sq s]
  · rw [rep]
    ring
#print axioms ratio_bound
