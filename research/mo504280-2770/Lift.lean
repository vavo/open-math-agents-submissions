import Cute
namespace Cute
open Nat
lemma lift_step {x y k n : ℕ} (hk : 1 ≤ k) (hc : Covers x y)
    (hp : x*y ≡ n [MOD 7^k]) :
    ∃ a b : Fin 7, X a ∧ Y b ∧ Covers (x+7^k*a.val) (y+7^k*b.val) ∧
    (x+7^k*a.val)*(y+7^k*b.val) ≡ n [MOD 7^(k+1)] := by
  obtain ⟨z,hz⟩ := Nat.modEq_iff_dvd.mp hp
  have hd : 7 ∣ 7^k := dvd_pow_self 7 (by omega)
  obtain ⟨a,b,ha,hb,he⟩ := hc ⟨(z%7).toNat,by omega⟩
  refine ⟨a,b,ha,hb,?_,?_⟩
  · intro t
    obtain ⟨c,d,hc',hd',he'⟩ := hc t
    exact ⟨c,d,hc',hd', by simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hd,
      zero_mul, Nat.zero_mod, add_zero,Nat.mod_mod] using he'⟩
  · change (a.val*y+b.val*x)%7=(z%7).toNat at he
    have eq : (↑a.val * (y : ℤ) + ↑b.val * x)%7 = z%7 := by
      exact_mod_cast (show (((a.val*y+b.val*x)%7 : ℕ) : ℤ) = z%7 by omega)
    obtain ⟨u,hu⟩ : ∃ u : ℤ, z- (↑a.val * (y : ℤ) + ↑b.val * x) = 7*u := by exact ⟨z/7-(↑a.val * (y : ℤ) + ↑b.val * x)/7, by omega⟩
    obtain ⟨r,hr⟩ := hd
    rw [Nat.modEq_iff_dvd]
    push_cast at *
    refine ⟨u-r*(a.val:ℤ)*b.val,?_⟩
    have hr' : (7:ℤ)^k=7*r := by exact_mod_cast hr
    linear_combination hz + (7:ℤ)^k*hu - (7:ℤ)^k*a.val*b.val*hr'

lemma size {k x a : ℕ} (hx : x < 7^k) (ha : a<7) : x+7^k*a < 7^(k+1) := by
  have := Nat.mul_le_mul_left (7^k) (show a≤6 by omega)
  rw [pow_succ]
  omega

lemma units {n : ℕ} (hn : n % 7 ≠ 0) (k : ℕ) :
    ∃ x y, x < 7^(k+1) ∧ y < 7^(k+1) ∧ Block X (k+1) x ∧ Block Y (k+1) y ∧ Covers x y ∧ x*y ≡ n [MOD 7^(k+1)] := by
  induction k with
  | zero =>
    obtain ⟨x,y,hx,hy,he,hc⟩ := initial ⟨n%7,by omega⟩ hn
    exact ⟨x,y,x.isLt,y.isLt,fun z hz => by simpa using prepend hx x.isLt hz,
      fun z hz => by simpa using prepend hy y.isLt hz,hc,by simpa [ModEq] using he⟩
  | succ k ih =>
    obtain ⟨x,y,sx,sy,hx,hy,hc,hp⟩ := ih
    obtain ⟨a,b,ha,hb,hc',hp'⟩ := lift_step (by omega) hc hp
    exact ⟨_,_,size sx a.isLt,size sy b.isLt,hx.extend ha a.isLt,hy.extend hb b.isLt,hc',hp'⟩

theorem lowBounded (k n : ℕ) :
    ∃ x y, x < 7^k ∧ y < 7^k ∧ Block X k x ∧ Block Y k y ∧ x*y ≡ n [MOD 7^k] := by
  induction k generalizing n with
  | zero => exact ⟨0,0,by decide,by decide,by simp [Block],by simp [Block],by simp [ModEq];omega⟩
  | succ k ih =>
    by_cases hn : n%7 = 0
    · obtain ⟨x,y,sx,sy,hx,hy,hp⟩ := ih (n/7)
      refine ⟨7*x,_,by rw [pow_succ];omega,size sy (by decide),?_,hy.extend (a:=2) (by decide) (by decide),?_⟩
      · intro z hz
        rw [_root_.pow_succ', mul_assoc, ← left_distrib]
        simpa using prepend (a:=0) (A:=X) (by decide) (by decide) (hx z hz)
      · rw [_root_.pow_succ',mul_assoc]
        have h : x*(y+7^k*2) ≡ n/7 [MOD 7^k] := by
          rw [mul_add, mul_left_comm, add_comm]
          exact (ModEq.modulus_mul_add).trans hp
        simpa [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hn)] using h.mul_left' 7
    · obtain ⟨x,y,sx,sy,hx,hy,_,hp⟩ := units hn k
      exact ⟨x,y,sx,sy,hx,hy,hp⟩

theorem low (k n : ℕ) :
    ∃ x y, Block X k x ∧ Block Y k y ∧ x*y ≡ n [MOD 7^k] := by
  obtain ⟨x,y,_,_,hx,hy,hp⟩ := lowBounded k n
  exact ⟨x,y,hx,hy,hp⟩
end Cute
