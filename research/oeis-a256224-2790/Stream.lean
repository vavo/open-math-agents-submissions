import Base
import Mathlib.Data.Finset.Card

namespace Entry

def freeAt (m p k : ℕ) : Prop :=
  p ∣ v (k+1) ∧ (v (k+1)).Coprime m ∧ (v (k+2)).Coprime m

def packet (m p a : ℕ) : Prop :=
  ∃ b e t : ℕ, 0 < e ∧ m ∣ b ∧ b ∣ m^t ∧ a = b * p^e

theorem eligible {m p k a : ℕ} (hp : p.Prime) (h : freeAt m p k)
    (ha : packet m p a) : rule (v (k+1)) (v (k+2)) a := by
  obtain ⟨b,e,t,he,_,bt,rfl⟩ := ha
  obtain ⟨px,x,y⟩ := h
  have xb := (x.pow_right t).coprime_dvd_right bt
  have yb := (y.pow_right t).coprime_dvd_right bt
  have yp := ((adjacent (k+1)).coprime_dvd_left px).symm
  refine ⟨?_,yb.mul_right (yp.pow_right e)⟩
  have g := Nat.gcd_dvd_left (v (k+1)) (b*p^e)
  have sub := (xb.coprime_dvd_left g).dvd_of_dvd_mul_left
    (Nat.gcd_dvd_right (v (k+1)) (b*p^e))
  have pd := Nat.dvd_gcd px ((dvd_pow_self p he.ne').trans (dvd_mul_left (p^e) b))
  exact (hp.isPrimePow.pow he.ne').dvd sub (fun c => hp.not_dvd_one (c ▸ pd))

theorem required {m p k : ℕ} (miss : ∀ i, v i ≠ m) (hp : p.Prime)
    (ha : packet m p (v (k+3))) : freeAt m p k := by
  obtain ⟨b,e,t,_,mb,bt,h⟩ := ha
  have div : m ∣ v (k+3) := by rw [h];exact mb.trans (dvd_mul_right _ _)
  obtain ⟨x,y,_⟩ := outside miss div
  obtain ⟨r,hr,rx,rz⟩ := common k
  rw [h] at rz
  refine ⟨?_,x,y⟩
  rcases hr.dvd_mul.mp rz with rb|rp
  · exact False.elim (hr.not_dvd_one ((x : Nat.gcd _ _ = 1) ▸
      Nat.dvd_gcd rx (hr.dvd_of_dvd_pow (rb.trans bt))))
  · exact (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow rp) ▸ rx

#print axioms required
end Entry

namespace Entry
theorem forced_before {m p k a : ℕ} (hm : 1 < m) (miss : ∀ i, v i ≠ m)
    (hp : p.Prime) (h : freeAt m p k) (ha : packet m p a) (lt : a < v (k+3)) :
    ∃ j < k, freeAt m p j ∧ v (j+3) = a := by
  have seen : ∃ i < k+3, v i = a := by
    by_contra! hh
    exact lt.not_ge ((greedy k).2 a (eligible hp h ha) hh)
  obtain ⟨i,hi,hv⟩ := seen
  have big : 3 < a := by
    obtain ⟨b,e,t,he,mb,bt,rfl⟩ := ha
    have lo : 2 ≤ b := le_trans hm (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos bt (Nat.pow_pos (by omega))) mb)
    exact lt_of_lt_of_le (by decide : 3 < 2*2) (Nat.mul_le_mul lo (Nat.one_lt_pow he.ne' hp.one_lt))
  have low : 3 ≤ i := by
    by_contra! hlt
    interval_cases i <;> simp [v] at hv <;> omega
  obtain ⟨j,rfl⟩ : ∃ j, i=j+3 := ⟨i-3,by omega⟩
  exact ⟨j,by omega,required miss hp (hv.symm ▸ ha),hv⟩

theorem demand {m p k : ℕ} (hm : 1 < m) (miss : ∀ i, v i ≠ m)
    (hp : p.Prime) (h : freeAt m p k) (D : Finset ℕ)
    (all : ∀ a ∈ D, packet m p a ∧ a < v (k+3)) :
    D.card ≤ ((Finset.range k).filter fun j => p ∣ v (j+1) ∧
      (v (j+1)).Coprime m ∧ (v (j+2)).Coprime m).card := by
  apply le_trans _ (Finset.card_image_le (f := fun i => v (i+3)))
  apply Finset.card_le_card
  intro a ha
  obtain ⟨j,hj,hfree,eq⟩ := forced_before hm miss hp h (all a ha).1 (all a ha).2
  exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,hfree⟩,eq⟩

#print axioms demand
end Entry
