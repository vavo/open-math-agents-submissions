import Walk

open OMA.S_oeis_a261725
namespace DecimalWalk

lemma crossing {t d : ℕ} (lo : a t < 10^d) (hi : 10^d ≤ a (t+1)) :
    a t + 10^d ≤ a (t+1) := by
  obtain ⟨j, ⟨eq, dig⟩ | ⟨eq,_⟩⟩ := (choice t).1.2
  · by_cases h : d ≤ j
    · rw [eq]; exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) h) _
    obtain ⟨r, e⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ d by omega)
    have fac : (10:ℕ)^d = (10 * 10^r) * 10^j := by
      rw [e, pow_add, pow_succ, Nat.mul_comm (10^j * 10)]
      ac_rfl
    rw [fac] at lo hi
    have p : 0 < (10:ℕ)^j := by positivity
    have u := (Nat.div_lt_iff_lt_mul p).2 lo
    have v := (Nat.le_div_iff_mul_le p).2 hi
    rw [eq, Nat.add_div_right _ p] at v
    have g : a t / 10^j + 1 = 10 * 10^r := by omega
    apply False.elim
    apply dig
    have : (a t / 10^j + 1) % 10 = 0 := by rw [g, Nat.mul_mod_right]
    omega
  · have : a (t+1) ≤ a t := by rw [eq]; exact Nat.le_add_right _ _
    omega

theorem oddExit {t d : ℕ} (lo : a t < 10^(d+1)) (hi : 10^(d+1) ≤ a (t+1)) :
    ∃ i, i ≤ t ∧ t ≤ i+1 ∧ a i < 10^(d+1) ∧ a i / 10^d % 2 = 1 := by
  have h := crossing lo hi
  have p : 0 < (10:ℕ)^d := by positivity
  have u := lo
  rw [pow_succ, Nat.mul_comm] at u
  have v := (Nat.div_lt_iff_lt_mul p).2 u
  by_cases odd : a t / 10^d % 2 = 1
  · exact ⟨t,le_rfl,by omega,lo,odd⟩
  have sm := (Nat.div_lt_iff_lt_mul p).1 (by omega : a t / 10^d < 9)
  rw [pow_succ] at h
  obtain ⟨i, ei, e⟩ := skipped sm (by omega)
  refine ⟨i,by omega,by omega,?_,?_⟩
  · rw [e, pow_succ]; omega
  · rw [e, Nat.add_div_right _ p]; omega

end DecimalWalk
#print axioms DecimalWalk.oddExit

namespace DecimalWalk
def Exit (d t : ℕ) : Prop := a t < 10^(d+1) ∧ 10^(d+1) ≤ a (t+1)

/-- Inject all exits at or after a cutoff outside the block into its remaining odd bands. -/
theorem charge (d c : ℕ) (outside : 10^(d+1) ≤ a c) :
    ∃ f : {t : ℕ // c ≤ t ∧ Exit d t} → ℕ, Function.Injective f ∧
      ∀ t, f t ∉ terms c ∧ f t < 10^(d+1) ∧ f t / 10^d % 2 = 1 := by
  let T := {t : ℕ // c ≤ t ∧ Exit d t}
  have get (t : T) := oddExit t.property.2.1 t.property.2.2
  choose i h using get
  refine ⟨fun t => a (i t), ?_, ?_⟩
  · intro s t e
    have eq : i s = i t := walk_injective e
    obtain ⟨_,ls,us⟩ := s.property
    obtain ⟨_,lt,ut⟩ := t.property
    have se := (h s).1
    have te := (h t).1
    have sl := (h s).2.1
    have tl := (h t).2.1
    apply Subtype.ext
    rcases lt_trichotomy s.val t.val with l|r|l
    · have g : t.val = s.val + 1 := by omega
      rw [g] at lt
      omega
    · exact r
    · have g : s.val = t.val + 1 := by omega
      rw [g] at ls
      omega
  · intro t
    obtain ⟨le,ge,low,dig⟩ := h t
    refine ⟨?_,low,dig⟩
    intro mem
    obtain ⟨j,hj,e⟩ := (history _ _).mp mem
    have eq : j = i t := walk_injective e
    have lower := t.property.1
    have ne : t.val ≠ c := by
      intro ht
      have small := t.property.2.1
      rw [ht] at small
      omega
    have ie : i t = c := by omega
    rw [ie] at low
    omega
end DecimalWalk
#print axioms DecimalWalk.charge
