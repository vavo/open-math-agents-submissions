import Birth
import Mathlib.Tactic.Choose
namespace Entry

def gate (p M Q : ℕ) : Prop := ∃ j : ℕ, p ∣ v (j+1) ∧ v (j+1) ≤ Q*Q ∧
  v (j+2) ≤ Q*Q ∧ M < v (j+3)

theorem many_steps {p M Q : ℕ} (S : Finset ℕ) (size : M+1 < S.card)
    (h : ∀ a ∈ S, ∃ j, p ∣ v (j+1) ∧ v (j+1) ≤ Q*Q ∧ v (j+2) ≤ Q*Q ∧
        a = v (j+1)) : gate p M Q := by
  classical
  by_contra fail
  choose! idx eq using h
  have bound : S.card ≤ (Finset.range (M+1)).card := by
    apply Finset.card_le_card_of_injOn (fun a => v (idx a+3))
    · intro a ha
      obtain ⟨pa,x,y,_⟩ := eq a ha
      apply Finset.mem_range.mpr
      exact Nat.lt_succ_of_le (le_of_not_gt fun gt => fail ⟨_,pa,x,y,gt⟩)
    · intro a ha b hb ab
      have same : idx a = idx b := Nat.add_right_cancel (v_inj ab)
      rw [(eq a ha).2.2.2,(eq b hb).2.2.2,same]
  rw [Finset.card_range] at bound
  omega

theorem unblocked {p M Q : ℕ} (P : Finset ℕ) (size : M+1 < P.card)
    (bounds : ∀ q ∈ P, q.Prime ∧ 3 < q ∧ M < q ∧ q ≤ Q)
    (fail : ¬ gate p M Q) :
    ∃ q ∈ P, ∃ k, fresh q k ∧ ¬ p ∣ v (k+1) ∧ ¬ p ∣ v (k+2) := by
  classical
  have ex (q : ℕ) (hq : q ∈ P) := fresh_exists (bounds q hq).1 (bounds q hq).2.1
  choose! idx hi using ex
  by_contra no
  have bound : P.card ≤ (Finset.range (M+1)).card := by
    apply Finset.card_le_card_of_injOn (fun q => v (idx q+4))
    · intro q hq
      obtain ⟨pr,big,mq,qQ⟩ := bounds q hq
      have fq := hi q hq
      have cap := Nat.mul_le_mul qQ qQ
      have atx := birth_cap pr big fq (i:=idx q+1) (by omega)
      have aty := birth_cap pr big fq (i:=idx q+2) (by omega)
      have nz : ¬p ∣ v (idx q+1) := fun d => fail ⟨_,d,atx.2.trans cap,aty.2.trans cap,
        mq.trans_le (Nat.le_of_dvd (positive _) fq.2)⟩
      have py : p ∣ v (idx q+2) := by
        by_contra ng
        exact no ⟨q,hq,_,fq,nz,ng⟩
      obtain ⟨r,hr,rx,hit⟩ := first_birth pr fq.1 fq.2
      have cz : v (idx q+3) ≤ Q*Q := by
        rw [hit]
        exact Nat.mul_le_mul qQ ((atx.1 r hr rx).le.trans qQ)
      apply Finset.mem_range.mpr
      exact Nat.lt_succ_of_le (le_of_not_gt fun gt => fail ⟨idx q+1,py,aty.2.trans cap,cz,gt⟩)
    · intro q hq r hr e
      have same : idx q = idx r := Nat.add_right_cancel (v_inj e)
      exact unique_birth (bounds r hr).1 (hi q hq) (same.symm ▸ hi r hr) (bounds q hq).1
  rw [Finset.card_range] at bound
  omega
end Entry
