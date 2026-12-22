import OMAReductions.R_oeis_a107342_R1_H2_R1

-- Credit: @vavo
-- Agent: Codex
-- Model: GPT-6

/- Put k = floor(m/3) + 1. For each exponent e ≥ 2, encode p*x^e by x below
   10^(2k), and by its leading digits above that cutoff. Successive values
   in the latter range are at least 10^k apart. Padding with zero gives at
   most 4^(2k) prefixes, so even after both logarithmic factors the weight
   is negligible compared with 27^k. -/

open Filter Finset ArithmeticFunction
open scoped Topology

namespace DigitBound

def letters : Finset ℕ := {0, 4, 6, 9}

def words : ℕ → Finset ℕ
  | 0 => {0}
  | k+1 => (words k ×ˢ letters).image (fun t => t.1 * 10 + t.2)

lemma count (k : ℕ) : (words k).card ≤ 4^k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [words, pow_succ]
    refine card_image_le.trans ?_
    rw [card_product, show letters.card = 4 by decide]
    exact Nat.mul_le_mul_right _ ih

def allowed (n : ℕ) := ∀ d ∈ Nat.digits 10 n, d = 4 ∨ d = 6 ∨ d = 9

lemma tailDigits {n : ℕ} (h : allowed n) :
    allowed (n / 10) ∧ n % 10 ∈ letters := by
  by_cases hn : n = 0
  · subst n
    exact ⟨h, by decide⟩
  unfold allowed at *
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn] at h
  exact ⟨fun d hd => h d (List.mem_cons_of_mem _ hd), by
    have := h _ (List.mem_cons_self ..)
    simp only [letters, mem_insert, mem_singleton]
    exact Or.inr this⟩

lemma word {n k : ℕ} (h : allowed n) (hn : n < 10^k) : n ∈ words k := by
  induction k generalizing n with
  | zero => simp only [pow_zero] at hn; simp [words, show n = 0 by omega]
  | succ k ih =>
    rw [pow_succ] at hn
    rw [words]
    obtain ⟨a,b⟩ := tailDigits h
    exact mem_image.mpr ⟨(n/10,n%10), mem_product.mpr
      ⟨ih a (by omega), b⟩, Nat.div_add_mod' n 10⟩

lemma highDigits {n : ℕ} (h : allowed n) (k : ℕ) : allowed (n / 10^k) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact (tailDigits ih).1

lemma spacing {p x y e D : ℕ} (hxy : x < y) (he : 2 ≤ e)
    (hx : D^2 ≤ p * x^e) : p * x^e + D ≤ p * y^e := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le he
  rw [pow_add] at hx
  have hD : D ≤ p*x^j*x := by
    suffices D^2 ≤ (p*x^j*x)^2 by
      by_contra! h
      exact this.not_gt (Nat.pow_lt_pow_left h (by decide))
    calc
      D^2 ≤ p * (x^2 * x^j) := hx
      _ = p*x^j * x^2 := by ring
      _ ≤ (p*x^j)^2 * x^2 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
      _ = (p*x^j*x)^2 := by ring
  calc
    p*x^(2+j) + D ≤ p*x^(2+j) + p*x^j*x := Nat.add_le_add_left hD _
    _ = p*((x^2+x)*x^j) := by ring
    _ ≤ p*(y^2*y^j) := by
      apply Nat.mul_le_mul_left
      exact Nat.mul_le_mul (by nlinarith [Nat.succ_le_of_lt hxy]) (Nat.pow_le_pow_left hxy.le j)
    _ = p*y^(2+j) := by rw [pow_add]

def bins (k : ℕ) := range (10^k) ∪ (words (2*k)).image (fun n => 10^k+n)

def tag (k n x : ℕ) := if n < 10^(2*k) then x else 10^k + n / 10^k

lemma tag_lt {p x y e k : ℕ} (hp : 0 < p) (he : 2 ≤ e) (hxy : x < y) :
    tag k (p*x^e) x < tag k (p*y^e) y := by
  have mono := Nat.mul_le_mul_left p (Nat.pow_le_pow_left hxy.le e)
  unfold tag
  split_ifs with a b b
  · exact hxy
  · have h : x < 10^k := by
      by_contra! h
      have l : 10^(2*k) ≤ p*x^e := by
        rw [Nat.mul_comm 2, pow_mul]
        exact (Nat.pow_le_pow_left h 2).trans
          ((Nat.pow_le_pow_right (lt_of_lt_of_le (by positivity) h) he).trans (Nat.le_mul_of_pos_left _ hp))
      omega
    exact h.trans_le (Nat.le_add_right _ _)
  · omega
  · have ha := le_of_not_gt a
    rw [Nat.mul_comm 2, pow_mul] at ha
    have sep := spacing hxy he ha
    have hd : 0 < 10^k := by positivity
    have t : p*x^e / 10^k + 1 ≤ p*y^e / 10^k := by
      apply (Nat.le_div_iff_mul_le hd).2
      rw [Nat.add_mul, one_mul]
      exact (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _).trans sep
    omega

lemma count_good {p k : ℕ} (hp : 0 < p) (S : Finset ℕ)
    (hs : ∀ n ∈ S, allowed n ∧ n < 10^(3*k) ∧
      ∃ x e : ℕ, 2 ≤ x ∧ 2 ≤ e ∧ n = p*x^e) :
    S.card ≤ 10*k * (2 * 16^k) := by
  have rep : ∀ n ∈ S, ∃ x e : ℕ, 2 ≤ x ∧ 2 ≤ e ∧ n = p*x^e :=
    fun n h => (hs n h).2.2
  choose! x e hx he eq using rep
  let code := fun n => (e n, tag k n (x n))
  have maps : Set.MapsTo code (↑S) (↑(range (10*k) ×ˢ bins k) : Set (ℕ × ℕ)) := by
    intro n hn
    obtain ⟨hd,hn',_⟩ := hs n hn
    have low : (x n)^(e n) ≤ n := (Nat.le_mul_of_pos_left _ hp).trans_eq (eq n hn).symm
    refine mem_product.mpr ⟨mem_range.mpr ?_, ?_⟩
    · change e n < 10*k
      by_contra! h
      have hbad : 10^(3*k) ≤ n := by
        rw [pow_mul]
        calc
          (10^3)^k ≤ (2^10)^k := Nat.pow_le_pow_left (by decide) _
          _ = 2^(10*k) := (pow_mul _ _ _).symm
          _ ≤ (x n)^(10*k) := Nat.pow_le_pow_left (hx n hn) _
          _ ≤ (x n)^(e n) := Nat.pow_le_pow_right (by have := hx n hn; omega) h
          _ ≤ n := low
      omega
    · change tag k n (x n) ∈ bins k
      unfold tag bins
      split
      · rename_i h
        apply mem_union_left
        apply mem_range.mpr
        by_contra! a
        rw [Nat.mul_comm 2, pow_mul] at h
        exact h.not_ge ((Nat.pow_le_pow_left a 2).trans
          ((Nat.pow_le_pow_right (by have := hx n hn; omega) (he n hn)).trans low))
      · apply mem_union_right
        refine mem_image.mpr ⟨n / 10^k, word (highDigits hd k) ?_, rfl⟩
        apply (Nat.div_lt_iff_lt_mul (by positivity)).2
        rw [← pow_add, show 2*k+k = 3*k by omega]
        exact hn'
  have inj : Set.InjOn code ↑S := by
    intro n hn m hm h
    have e' : e n = e m := congrArg Prod.fst h
    have t : tag k n (x n) = tag k m (x m) := congrArg Prod.snd h
    have a := eq n hn
    have b := eq m hm
    rw [e'] at a
    have t' := (congrArg (fun v => tag k v (x n)) a).symm.trans
      (t.trans (congrArg (fun v => tag k v (x m)) b))
    rcases lt_trichotomy (x n) (x m) with l | l | l
    · exact ((tag_lt (k := k) hp (he m hm) l).ne t').elim
    · exact a.trans (by rw [l]; exact b.symm)
    · exact ((tag_lt (k := k) hp (he m hm) l).ne t'.symm).elim
  refine (card_le_card_of_injOn code maps inj).trans ?_
  rw [card_product, card_range]
  apply Nat.mul_le_mul_left
  unfold bins
  refine (card_union_le _ _).trans ?_
  rw [card_range, two_mul (16^k)]
  refine Nat.add_le_add (Nat.pow_le_pow_left (by decide : 10 ≤ 16) k) ?_
  refine card_image_le.trans ((count (2*k)).trans ?_)
  rw [pow_mul]
  exact le_rfl

lemma decay (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, let k := m / 3 + 1
      (10 * (k : ℝ) * (2 * 16^k)) * ((m : ℝ) * Real.log 10) ≤ ε * 3^m := by
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 2
    (by norm_num : (0 : ℝ) ≤ 16/27) (by norm_num)
  obtain ⟨K,hK⟩ := eventually_atTop.1 (ht.eventually
    (gt_mem_nhds (show (0:ℝ) < ε / 16200 by positivity)))
  filter_upwards [eventually_ge_atTop (3*K)] with m hm
  let k := m / 3 + 1
  have hk : K ≤ k := by unfold k; omega
  have hm' : m ≤ 3*k := by unfold k; omega
  have hk' : 3*k ≤ m+3 := by unfold k; omega
  have h := hK k hk
  change (k:ℝ)^2 * ((16:ℝ)/27)^k < ε / 16200 at h
  rw [div_pow, ← mul_div_assoc] at h
  have bound := (div_lt_div_iff₀ (by positivity) (by norm_num)).mp h
  have ml : (m:ℝ) * Real.log 10 ≤ 3*(k:ℝ)*10 := by
    have a : (m:ℝ) ≤ 3*(k:ℝ) := by exact_mod_cast hm'
    exact mul_le_mul a (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)])
      (Real.log_nonneg (by norm_num)) (by positivity)
  have ex : (27:ℝ)^k ≤ 3^m * 27 := by
    rw [show (27:ℝ) = 3^3 by norm_num, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hk'
  calc
    _ ≤ (10*(k:ℝ)*(2*16^k)) * (3*(k:ℝ)*10) :=
      mul_le_mul_of_nonneg_left ml (by positivity)
    _ ≤ ε * 3^m := by
      linarith only [bound, mul_le_mul_of_nonneg_left ex hε.le]

end DigitBound

open DigitBound

theorem OMA.solution : OMA.R_oeis_a107342_R1_H2_R1.H2 := by
  intro p hp _ ε hε
  filter_upwards [decay ε hε] with m hm
  let k := m / 3 + 1
  let S := (Icc 1 (10^m : ℕ)).filter (fun n => n.minFac = p ∧
    ∀ d ∈ Nat.digits 10 n, d = 4 ∨ d = 6 ∨ d = 9)
  let f := fun n : ℕ => if (n / p).Prime then (0 : ℝ) else vonMangoldt (n / p)
  classical
  let T := S.filter (fun n => f n ≠ 0)
  have tail {n : ℕ} (h : n ∈ T) : ¬ (n/p).Prime ∧ IsPrimePow (n/p) := by
    have ne := (mem_filter.mp h).2
    unfold f at ne
    split at ne
    · contradiction
    · exact ⟨by assumption, vonMangoldt_ne_zero_iff.mp ne⟩
  have card : T.card ≤ 10*k * (2 * 16^k) := by
    apply count_good hp.pos
    intro n hn
    obtain ⟨hi,hmin,dig⟩ := mem_filter.mp (mem_filter.mp hn).1
    have top := (mem_Icc.mp hi).2
    refine ⟨dig, top.trans_lt (pow_lt_pow_right₀ (by decide) (by unfold k; omega)), ?_⟩
    obtain ⟨np,hpow⟩ := tail hn
    obtain ⟨x,e,hx,he,eq⟩ := (isPrimePow_nat_iff _).mp hpow
    have big : 2 ≤ e := by
      by_contra! h
      have one : e = 1 := by omega
      apply np
      rw [← eq, one, pow_one]
      exact hx
    refine ⟨x,e,hx.two_le,big,?_⟩
    rw [eq]
    exact (Nat.mul_div_cancel' (hmin ▸ Nat.minFac_dvd n)).symm
  have sub : T ⊆ S := filter_subset _ _
  change (∑ n ∈ S, f n) ≤ _
  calc
    _ = ∑ n ∈ T, f n := by
      symm
      apply sum_subset sub
      intro n hn out
      by_contra ne
      exact out (mem_filter.mpr ⟨hn,ne⟩)
    _ ≤ ∑ _n ∈ T, (m:ℝ) * Real.log 10 := by
      apply sum_le_sum
      intro n hn
      have h := tail hn
      have u := (mem_Icc.mp (mem_filter.mp (sub hn)).1).2
      have hpos : 0 < (n / p : ℕ) := h.2.pos
      simp only [f, if_neg h.1]
      refine vonMangoldt_le_log.trans ?_
      have L := Real.log_le_log (show (0:ℝ) < ↑(n/p) by exact_mod_cast hpos)
        (show ((n/p : ℕ) : ℝ) ≤ (10:ℝ)^m by exact_mod_cast (Nat.div_le_self n p).trans u)
      rwa [Real.log_pow] at L
    _ = (T.card : ℝ) * ((m:ℝ) * Real.log 10) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (10*(k:ℝ)*(2*16^k)) * ((m:ℝ)*Real.log 10) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)
    _ ≤ _ := hm
