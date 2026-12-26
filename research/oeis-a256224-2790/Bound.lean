import Lift
namespace Entry
open Finset

theorem tall {M w : ℕ} (hm : 100 ≤ M) (hw : 0 < w) (hw' : w ≤ M^48)
    (S : Finset ℕ) (h : ∀ p ∈ S, M < p ∧ Nat.Prime p ∧ p ∣ w) : S.card < 48 := by
  by_contra! lo
  have dvd : (∏ p ∈ S, p) ∣ w :=
    prod_primes_dvd _ (fun p hp => (h p hp).2.1.prime) (fun p hp => (h p hp).2.2)
  have lb := Nat.le_of_dvd hw dvd
  have pp : (M+1)^S.card ≤ ∏ p ∈ S, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun i _ => Nat.zero_le _) fun p hp => (h p hp).1
  have lt : M^48 < (M+1)^48 := Nat.pow_lt_pow_left (Nat.lt_succ_self M) (by decide)
  exact lt.not_ge ((Nat.pow_le_pow_right (by omega : 0 < M+1) lo).trans
    (pp.trans (lb.trans hw')))

def band (N : ℕ) := Nat.primesLE (N^3) \ Nat.primesLE N

theorem band_mem {N t : ℕ} (h : t ∈ band N) : t.Prime ∧ N < t ∧ t ≤ N^3 := by
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp a
  exact ⟨pr,lt_of_not_ge fun h => b (Nat.mem_primesLE.mpr ⟨h,pr⟩),le⟩

theorem window {M p : ℕ} (hm : 100 ≤ M) (hp : p.Prime) (pm : p ≤ M) :
    gate p M (M^12) := by
  have big : M ≤ M^4 := Nat.le_self_pow (by decide) _
  have large := many_primes (hm.trans big)
  apply gate_of_primes (L:=M^3) hp (band (M^4))
  · unfold band;omega
  · intro q hq
    obtain ⟨pr,lo,hi⟩ := band_mem hq
    rw [← pow_mul] at hi
    have mul : p * M^3 ≤ M^4 := by
      rw [show M^4 = M*M^3 by ring]
      exact Nat.mul_le_mul_right _ pm
    exact ⟨pr,by omega,by omega,hi,mul.trans_lt lo⟩
  · intro w hw hw'
    let S := band M
    let B := S.filter (fun p => p ∣ w)
    have wt : w ≤ M^48 := by convert hw' using 1; ring
    have bad : B.card < 48 := by
      apply tall hm hw wt
      intro p h
      obtain ⟨a,b⟩ := Finset.mem_filter.mp h
      obtain ⟨pr,lo,_⟩ := band_mem a
      exact ⟨lo,pr,b⟩
    refine ⟨S \ B,?_,?_⟩
    · have v := Finset.le_card_sdiff B S
      have sz : M+50 < S.card := many_primes hm
      omega
    · intro p h
      obtain ⟨a,b⟩ := mem_sdiff.mp h
      obtain ⟨pr,lo,hi⟩ := band_mem a
      exact ⟨pr.pos,hi,pr.coprime_iff_not_dvd.mpr fun d => b (mem_filter.mpr ⟨a,d⟩)⟩

#print axioms window
end Entry
