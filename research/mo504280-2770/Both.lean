import Band
namespace Cute
open Nat OMA.S_mo_504280
lemma inner {u v n s : ℕ} (h : Band (3*n) s u v) :
    u*v*s ≤ n ∧ n ≤ (u+1)*(v+1)*s := by
  unfold Band at h
  have h1 : 3*(u*v*s) ≤ u*(3*v+1)*s := by
    rw [show 3*(u*v*s) = u*(3*v)*s by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have h2 : (u+1)*(3*v+2)*s ≤ 3*((u+1)*(v+1)*s) := by
    rw [show 3*((u+1)*(v+1)*s) = (u+1)*(3*v+3)*s by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  omega

theorem both (k m n r : ℕ) (h : Band (3*n) (49^k*(7^m)^2) 48 24) :
    ∃ w, IsCute 7 w ∧ w ≡ r [MOD 7^m] ∧
      w ≤ n+74*7^k*(7^m)^2 ∧ n ≤ w+74*7^k*(7^m)^2 := by
  have hx : Good X 48 := by
    exact prepend (a:=6) (z:=6) (by decide) (by decide)
      (prepend (a:=6) (z:=0) (by decide) (by decide) (by simp [Good]))
  have hy : Good Y 24 := by
    exact prepend (a:=3) (z:=3) (by decide) (by decide)
      (prepend (a:=3) (z:=0) (by decide) (by decide) (by simp [Good]))
  obtain ⟨u,v,hu,hv,ht,hu1,hu2,hv1,hv2⟩ := refineHigh k _ _ 48 24
    (by unfold Ratio;decide) hx hy h
  obtain ⟨a,b,sa,sb,ha,hb,hab⟩ := lowBounded m r
  have pk : 0 < (7:ℕ)^k := by positivity
  have pm : 0 < (7:ℕ)^m := by positivity
  have lo₁ := Nat.le_mul_of_pos_left u pm
  have lo₂ := Nat.le_mul_of_pos_left v pm
  refine ⟨(a+7^m*u)*(b+7^m*v),⟨_,_,by omega,by omega,rfl,List.disjoint_left.mpr ?_⟩,?_,?_⟩
  · intro d hx' hy'
    have hu' := ha _ hu d hx'
    have hv' := hb _ hv d hy'
    unfold X at hu'
    unfold Y at hv'
    omega
  · rw [add_comm a,add_comm b]
    exact (ModEq.modulus_mul_add.mul ModEq.modulus_mul_add).trans hab
  · have hn := inner ht
    have hlo : u*v*(7^m)^2 ≤ (a+7^m*u)*(b+7^m*v) := by
      rw [show u*v*(7^m)^2=7^m*u*(7^m*v) by ring]
      exact Nat.mul_le_mul (by omega) (by omega)
    have hhi : (a+7^m*u)*(b+7^m*v) ≤ (u+1)*(v+1)*(7^m)^2 := by
      rw [show (u+1)*(v+1)*(7^m)^2=(7^m+7^m*u)*(7^m+7^m*v) by ring]
      exact Nat.mul_le_mul (by omega) (by omega)
    have hw : (u+1)*(v+1)*(7^m)^2 ≤ u*v*(7^m)^2+74*7^k*(7^m)^2 := by
      rw [← add_mul,show (u+1)*(v+1)=u*v+u+v+1 by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
#print axioms both
end Cute
