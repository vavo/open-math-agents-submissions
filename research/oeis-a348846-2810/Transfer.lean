import Balance
namespace OMA.R_oeis_a348846_R2
open OMA.S_oeis_a348846 MarkRecord MarkRecord.Event

/-- Evaluate the p column using only fixed-point bits from larger prime columns. -/
noncomputable def column (p : ℕ) (isFixed : ℕ → Prop) (i : ℕ) : Event := by
  classical
  exact if i < 2 then skip else
    let q := greatestPrimeFactor i
    if q = p then
      if greatestPrimeFactor (i / p) = p then special else ordinary
    else if p < q ∧ greatestPrimeFactor (i / q) = p ∧ ¬ isFixed i then incoming
    else skip

theorem column_eq {p : ℕ} (hp : p.Prime) (_ho : p%2=1) :
    column p (fun i => a i = i) = event p := by
  classical
  funext i
  by_cases small : i < 2
  · simp [column,event,small]
  have hi := Nat.le_of_not_lt small
  by_cases same : greatestPrimeFactor i = p
  · simp [column,event,small,same]
  have test : greatestPrimeFactor (a i) = p ↔
      p < greatestPrimeFactor i ∧ greatestPrimeFactor (i / greatestPrimeFactor i) = p ∧
        a i ≠ i := by
    have back (h : p < greatestPrimeFactor i) (f : a i ≠ i) :
        a i = i / greatestPrimeFactor i := by
      have q := Nat.prime_of_mem_primeFactors (gpf_mem hi)
      have odd := q.eq_two_or_odd.resolve_left (by have := hp.two_le; omega)
      exact actual_entry q odd hi rfl (mt (unseen_iff hi).mp f)
    constructor
    · intro src
      have dv : p ∣ a i := src ▸ gpf_dvd (a i)
      have lt := lt_of_le_of_ne (gpf_upper hp (dv.trans (a_dvd i)) (by omega)) (Ne.symm same)
      have f : a i ≠ i := fun e => same (e ▸ src)
      exact ⟨lt,(back lt f) ▸ src,f⟩
    · rintro ⟨lt,h,f⟩
      rwa [back lt f]
  simp [column,event,small,same,test]

theorem exact_column {p n : ℕ} (hp : p.Prime) (ho : p%2=1)
    (hn : 1 < n) (tag : greatestPrimeFactor n=p) :
    let v := ((List.range n).map (column p (fun i => a i = i))).foldl scan init
    a n = n ↔ v.d = v.peak ∧ (v.peak-v.anchor)%2=0 := by
  rw [column_eq hp ho]
  exact fixed_record hp ho hn tag

#print axioms exact_column
end OMA.R_oeis_a348846_R2
