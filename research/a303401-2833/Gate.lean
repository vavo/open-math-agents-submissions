import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace Pentagonal
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 512

theorem base (n : ℕ) : ∃ c d : ℕ, c ≤ 11 ∧ d ≤ 11 ∧
    n%25 = (52+3^c+3^d)%25 ∧ (n+1)%11 ≠ (3^c+3^d)%11 := by
  generalize e : n%25 = r
  have h : r < 25 := e ▸ Nat.mod_lt _ (by decide)
  interval_cases r
  · by_cases q : (n+1)%11 = 3
    · exact ⟨10,10,by decide,by decide,by decide,by rw [q]; decide⟩
    · exact ⟨7,8,by decide,by decide,by decide,q⟩
  · by_cases q : (n+1)%11 = 5
    · exact ⟨7,7,by decide,by decide,by decide,by rw [q]; decide⟩
    · exact ⟨4,5,by decide,by decide,by decide,q⟩
  · by_cases q : (n+1)%11 = 2
    · exact ⟨1,11,by decide,by decide,by decide,by rw [q]; decide⟩
    · exact ⟨0,10,by decide,by decide,by decide,q⟩
  · by_cases q : (n+1)%11 = 5
    · exact ⟨3,10,by decide,by decide,by decide,by rw [q]; decide⟩
    · exact ⟨5,9,by decide,by decide,by decide,q⟩
  · by_cases q : (n+1)%11 = 2
    · exact ⟨2,5,by decide,by decide,by decide,by rw [q]; decide⟩
    · exact ⟨0,0,by decide,by decide,by decide,q⟩
  · by_cases q : (n+1)%11 = 6
    · exact ⟨6,10,by decide,by decide,by decide,by rw [q]; decide⟩
    · exact ⟨0,3,by decide,by decide,by decide,q⟩
  · by_cases q : (n+1)%11 = 4
    · exact ⟨3,3,by decide,by decide,by decide,by rw [q]; decide⟩
    · exact ⟨0,1,by decide,by decide,by decide,q⟩
  · by_cases q : (n+1)%11 = 8
    · exact ⟨0,6,by decide,by decide,by decide,by rw [q]; decide⟩
    · exact ⟨1,3,by decide,by decide,by decide,q⟩
  · by_cases q : (n+1)%11 = 6
    · exact ⟨3,6,by decide,by decide,by decide,by rw [q]; decide⟩
    · exact ⟨1,1,by decide,by decide,by decide,q⟩
  · by_cases q : (n+1)%11 = 5
    · exact ⟨1,6,by decide,by decide,by decide,by rw [q]; decide⟩
    · exact ⟨0,4,by decide,by decide,by decide,q⟩
  · by_cases q : (n+1)%11 = 9
    · exact ⟨6,6,by decide,by decide,by decide,by rw [q]; decide⟩
    · exact ⟨3,4,by decide,by decide,by decide,q⟩
  · by_cases q : (n+1)%11 = 7
    · exact ⟨0,9,by decide,by decide,by decide,by rw [q]; decide⟩
    · exact ⟨1,4,by decide,by decide,by decide,q⟩
  · by_cases q : (n+1)%11 = 10
    · exact ⟨4,6,by decide,by decide,by decide,by rw [q]; decide⟩
    · exact ⟨0,2,by decide,by decide,by decide,q⟩
  · by_cases q : (n+1)%11 = 3
    · exact ⟨5,5,by decide,by decide,by decide,by rw [q]; decide⟩
    · exact ⟨2,3,by decide,by decide,by decide,q⟩
  · by_cases q : (n+1)%11 = 1
    · exact ⟨4,4,by decide,by decide,by decide,by rw [q]; decide⟩
    · exact ⟨1,2,by decide,by decide,by decide,q⟩
  · by_cases q : (n+1)%11 = 1
    · exact ⟨0,7,by decide,by decide,by decide,by rw [q]; decide⟩
    · exact ⟨2,6,by decide,by decide,by decide,q⟩
  · by_cases q : (n+1)%11 = 3
    · exact ⟨1,8,by decide,by decide,by decide,by rw [q]; decide⟩
    · exact ⟨3,7,by decide,by decide,by decide,q⟩
  · by_cases q : (n+1)%11 = 2
    · exact ⟨1,7,by decide,by decide,by decide,by rw [q]; decide⟩
    · exact ⟨2,4,by decide,by decide,by decide,q⟩
  · by_cases q : (n+1)%11 = 1
    · exact ⟨9,9,by decide,by decide,by decide,by rw [q]; decide⟩
    · exact ⟨6,7,by decide,by decide,by decide,q⟩
  · by_cases q : (n+1)%11 = 9
    · exact ⟨2,9,by decide,by decide,by decide,by rw [q]; decide⟩
    · exact ⟨4,8,by decide,by decide,by decide,q⟩
  · by_cases q : (n+1)%11 = 7
    · exact ⟨4,7,by decide,by decide,by decide,by rw [q]; decide⟩
    · exact ⟨2,2,by decide,by decide,by decide,q⟩
  · by_cases q : (n+1)%11 = 2
    · exact ⟨8,9,by decide,by decide,by decide,by rw [q]; decide⟩
    · exact ⟨0,5,by decide,by decide,by decide,q⟩
  · by_cases q : (n+1)%11 = 6
    · exact ⟨2,8,by decide,by decide,by decide,by rw [q]; decide⟩
    · exact ⟨3,5,by decide,by decide,by decide,q⟩
  · by_cases q : (n+1)%11 = 4
    · exact ⟨2,7,by decide,by decide,by decide,by rw [q]; decide⟩
    · exact ⟨1,5,by decide,by decide,by decide,q⟩
  · by_cases q : (n+1)%11 = 4
    · exact ⟨8,8,by decide,by decide,by decide,by rw [q]; decide⟩
    · exact ⟨5,6,by decide,by decide,by decide,q⟩

theorem liftStep (B E n c d : ℕ) (hb : 1 < B)
    (h : n%B = (52+3^c+3^d)%B)
    (hne : (n+1)%11 ≠ (3^c+3^d)%11)
    (hE : ∀ j : Fin 5, (3^(E*j.val))%(5*B) = 1+B*j.val)
    (h11 : 3^E%11 = 1) :
    ∃ D : ℕ, D ≤ d + 4*E ∧ n%(5*B) = (52+3^c+3^D)%(5*B) ∧
      (n+1)%11 ≠ (3^c+3^D)%11 := by
  have unit : 3^d%5 ≠ 0 := by
    clear h hne
    induction d with
    | zero => decide
    | succ i ih =>
      rw [pow_succ,Nat.mul_mod,show 3%5=3 by decide]
      omega
  have all : ∀ u v w : Fin 5, w.val ≠ 0 →
      ∃ j : Fin 5, u.val = (v.val+w.val*j.val)%5 := by decide
  let S := 52+3^c+3^d
  obtain ⟨j,hj⟩ := all ⟨n/B%5,by omega⟩ ⟨S/B%5,by omega⟩ ⟨3^d%5,by omega⟩ unit
  have ht : n/B ≡ S/B+3^d*j.val [MOD 5] := by
    change n/B%5 = (S/B+3^d*j.val)%5
    rw [Nat.add_mod (S/B), Nat.mul_mod (3^d), Nat.mod_eq_of_lt j.isLt, Nat.add_mod_mod]
    exact hj
  refine ⟨d+E*j.val, Nat.add_le_add_left (by rw [mul_comm]; exact Nat.mul_le_mul_right E (by omega)) _, ?_, ?_⟩
  · have f := (ht.mul_left' B).add_left (n%B)
    rw [Nat.mod_add_div,mul_comm B 5] at f
    have e : 3^(E*j.val) ≡ 1+B*j.val [MOD 5*B] := by
      change _ % _ = _ % _
      rw [hE, Nat.mod_eq_of_lt (show 1+B*j.val < 5*B by
        have z := Nat.mul_le_mul_left B (show j.val ≤ 4 by omega)
        omega)]
    have z := (e.mul_left (3^d)).add_left (52+3^c)
    rw [pow_add]
    apply f.trans
    apply Nat.ModEq.symm
    apply z.trans
    apply congrArg (fun v : ℕ => v % (5*B))
    rw [h, Nat.mul_add B, ← Nat.add_assoc]
    change _ = S%B+B*(S/B)+_
    rw [Nat.mod_add_div]
    unfold S
    ring
  · have f : 3^E ≡ 1 [MOD 11] := h11
    have g := ((f.pow j.val).mul_left (3^d)).add_left (3^c)
    rw [one_pow,mul_one,← pow_mul,← pow_add] at g
    exact fun k => hne (k.trans g)

theorem gate (n : ℕ) : ∃ c d : ℕ, c ≤ 11 ∧ d ≤ 491 ∧
    n%625 = (52+3^c+3^d)%625 ∧ (n+1)%11 ≠ (3^c+3^d)%11 := by
  obtain ⟨c,d,hc,hd,h,hne⟩ := base n
  obtain ⟨j,hj,r,s⟩ := liftStep 25 20 n c d (by decide) h hne (by decide) (by decide)
  obtain ⟨k,hk,v,w⟩ := liftStep 125 100 n c j (by decide) r s (by decide) (by decide)
  exact ⟨c,k,hc,by omega,v,w⟩

theorem candidates (n : ℕ) :
    ∃ c d : ℕ, c ≤ 11 ∧ d ≤ 491 ∧ ∀ j : ℕ,
      52 + 3^c + 3^(d+500*j) ≤ n →
      ∃ t : ℕ, 625*t + 52 + 3^c + 3^(d+500*j) = n ∧ ¬ 11 ∣ 12*t+1 := by
  obtain ⟨c,d,hc,hd,h,r⟩ := gate n
  refine ⟨c,d,hc,hd,?_⟩
  intro j hj
  have u (m : ℕ) (hm : 3^500 ≡ 1 [MOD m]) : 3^(d+500*j) ≡ 3^d [MOD m] := by
    have v := (hm.pow j).mul_left (3^d)
    rwa [one_pow,mul_one,← pow_mul,← pow_add] at v
  have x := (u 625 (by decide)).add_left (52+3^c)
  have y := (u 11 (by decide)).add_left (3^c)
  unfold Nat.ModEq at x y
  refine ⟨(n-(52+3^c+3^(d+500*j)))/625, ?_⟩
  omega

end Pentagonal
#print axioms Pentagonal.candidates
