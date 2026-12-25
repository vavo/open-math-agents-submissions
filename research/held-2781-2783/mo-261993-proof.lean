import OMAStatements.S_mo_261993

-- Credit: @vavo
open OMA.S_mo_261993
namespace OMA.Ladder261993
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {P : Matrix Ω Ω ℝ}

lemma next (P : Matrix Ω Ω ℝ) (t : ℕ) (A : Ω) (U : Finset Ω) :
    reach P (t+1) A U = ∑ x, (P^t) A x * (∑ y ∈ U, P x y) := by
  unfold reach
  simp only [pow_succ,Matrix.mul_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

lemma prob (h : IsStochastic P) (t : ℕ) (A : Ω) :
    (∀ x, 0 ≤ (P^t) A x) ∧ ∑ x, (P^t) A x = 1 := by
  induction t with
  | zero =>
    simp [Matrix.one_apply]
    intro x
    split <;> norm_num
  | succ t ih =>
    constructor
    · intro x
      rw [pow_succ,Matrix.mul_apply]
      exact Finset.sum_nonneg fun y _ => mul_nonneg (ih.1 y) (h.1 y x)
    · change reach P (t+1) A Finset.univ = 1
      rw [next]
      simp only [h.2,mul_one,ih.2]

lemma event (t : ℕ) (A : Ω) (U : Finset Ω) (a : ℝ) :
    ∑ x, (P^t) A x * (if x ∈ U then a else 0) = reach P t A U * a := by
  simp only [mul_ite,mul_zero,Finset.sum_ite_mem,Finset.univ_inter,reach,Finset.sum_mul]

lemma retain (h : IsStochastic P) (A : Ω) (U : Finset Ω) (c : ℝ)
    (g : ∀ x ∈ U, c ≤ ∑ y ∈ U, P x y) (t : ℕ) :
    reach P t A U * c ≤ reach P (t+1) A U := by
  rw [← event,next]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ((prob h t A).1 x)
  split
  · exact g x ‹_›
  · exact Finset.sum_nonneg fun y _ => h.1 x y

lemma advance (h : IsStochastic P) (A : Ω) {p e : ℝ} (he : 0 ≤ e)
    {n : ℕ} {S : ℕ → Finset Ω} (L : IsLadder P n S p e) {k : ℕ} (hk : k < n) (t : ℕ) :
    reach P t A (S k) * p + reach P t A (S (k+1)) * (1-p) - e ≤
      reach P (t+1) A (S (k+1)) := by
  rw [← event,← event,next]
  have w := prob h t A
  conv_lhs => rhs; rw [← one_mul e, ← w.2, Finset.sum_mul]
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [← mul_add,← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (w.1 x)
  by_cases b : x ∈ S (k+1)
  · rw [if_pos b,if_pos (L.decreasing k hk b)]
    linarith [L.longevity _ hk x b]
  rw [if_neg b]
  split
  · linarith [L.advance k hk x ‹_›]
  · linarith [show 0 ≤ ∑ y ∈ S (k+1), P x y from Finset.sum_nonneg fun y _ => h.1 x y]

lemma bound (h : IsStochastic P) (t : ℕ) (A : Ω) (U : Finset Ω) :
    0 ≤ reach P t A U ∧ reach P t A U ≤ 1 := by
  have w := prob h t A
  exact ⟨Finset.sum_nonneg fun x _ => w.1 x,(Finset.sum_le_univ_sum_of_nonneg w.1).trans_eq w.2⟩

lemma block (h : IsStochastic P) (A : Ω) {p e : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (he : 0 ≤ e)
    {n : ℕ} {S : ℕ → Finset Ω} (L : IsLadder P n S p e) {k : ℕ} (hk : k < n) (t m : ℕ) :
    reach P t A (S k) * (1-(1-p)^m) - m*e ≤ reach P (t+m) A (S (k+1)) := by
  have stay (j : ℕ) : reach P t A (S k) - j*e ≤ reach P (t+j) A (S k) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc]
      push_cast
      have z := retain h A _ _ (L.longevity k hk.le) (t+j)
      nlinarith [mul_le_mul_of_nonneg_right (bound h (t+j) A (S k)).2 he]
  induction m with
  | zero => simpa using (bound h t A (S (k+1))).1
  | succ m ih =>
    rw [← Nat.add_assoc,pow_succ]
    push_cast
    have z := advance h A he L hk (t+m)
    linarith [mul_le_mul_of_nonneg_right (stay m) hp,
      mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hp')]

lemma ladder (h : IsStochastic P) {n : ℕ} {S : ℕ → Finset Ω} {p e : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (he : 0 ≤ e) (L : IsLadder P n S p e)
    (m : ℕ) (A : Ω) (ha : A ∈ S 0) (k : ℕ) (hk : k ≤ n) :
    (1-(1-p)^m)^k - (k*m : ℕ)*e ≤ reach P (k*m) A (S k) := by
  induction k with
  | zero => simp [reach,Matrix.one_apply,ha]
  | succ k ih =>
    have z := block h A hp hp' he L hk (k*m) m
    have w := mul_le_mul_of_nonneg_right (ih (by omega))
      (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp') (show 1-p ≤ 1 by linarith) (n:=m)))
    rw [Nat.succ_mul,pow_succ]
    push_cast at *
    have b : 0 ≤ (1-p)^m := pow_nonneg (by linarith) _
    linarith [show 0 ≤ (k:ℝ)*m*e*(1-p)^m by positivity]

lemma direct (h : IsStochastic P) (L : Finset Ω) (q : ℝ) (hq : 0 ≤ q)
    (g : ∀ x ∉ L, ∑ y ∈ L, P x y ≤ q) (T : ℕ) (A : Ω) (ha : A ∉ L) :
    reach P T A L ≤ T*q := by
  induction T with
  | zero => simp [reach,Matrix.one_apply,ha]
  | succ t ih =>
    have w := prob h t A
    have u : reach P (t+1) A L ≤ reach P t A L + q := by
      rw [next]
      conv_rhs =>
        lhs; rw [← mul_one (reach P t A L),← event]
      conv_rhs => rhs; rw [← one_mul q,← w.2,Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (w.1 x)
      split
      · exact (Finset.sum_le_univ_sum_of_nonneg (h.1 x)).trans
          ((h.2 x).le.trans (by linarith))
      · simpa using g x ‹_›
    push_cast
    linarith

lemma stochastic (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) (b : Prop) [Decidable b] :
    IsStochastic (parts n p b) := by
  have : 0 ≤ 1-p := by linarith
  constructor
  · intro x y
    apply Finset.sum_nonneg
    intro R _
    split <;> positivity
  · intro x
    unfold parts
    rw [Finset.sum_comm]
    simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    simpa using Fintype.sum_pow_mul_eq_add_pow (Fin n) p (1-p)

lemma supply {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (X R : Finset (Fin n))
    (U : Finset (Finset (Fin n))) (hh : X ∪ R ∈ U) :
    p^R.card * (1-p)^(n-R.card) ≤ ∑ y ∈ U, parts n p True X y := by
  have : 0 ≤ 1-p := by linarith
  apply le_trans _ (Finset.single_le_sum (f:=fun y => parts n p True X y)
    (fun y _ => (stochastic n p hp hu True).1 X y) hh)
  unfold parts
  simp only [or_true,if_true]
  apply le_trans _ (Finset.single_le_sum (a:=R) (s:=Finset.univ) _ (Finset.mem_univ R))
  · simp
  · intro a _
    split <;> positivity

lemma retained {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (X : Finset (Fin n))
    (U : Finset (Finset (Fin n))) (hh : ∀ R, X ∪ R ∈ U) :
    1 ≤ ∑ y ∈ U, parts n p True X y := by
  rw [← (stochastic n p hp hu True).2 X]
  apply le_of_eq
  symm
  apply Finset.sum_subset (Finset.subset_univ U)
  intro y _ hy
  apply Finset.sum_eq_zero
  intro R _
  have ne : X ∪ R ≠ y := fun e => hy (e ▸ hh R)
  simp [ne]

lemma instant {n : ℕ} (p : ℝ) (X : Finset (Fin n)) (h : X ∉ ({Finset.univ} : Finset _)) :
    ∑ y ∈ ({Finset.univ} : Finset (Finset (Fin n))), parts n p False X y ≤ p^n := by
  simp only [Finset.mem_singleton] at h
  simp [parts,h,mul_ite]

lemma two {n : ℕ} (hn : 1 < n) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    {q : ℝ} (hq : q = p^(n-1)*(1-p)) (h0 : 0 ≤ q) (h1 : q ≤ 1) (m : ℕ) :
    (1-(1-q)^m)^2 ≤ reach (parts n p True) (2*m) ∅ {Finset.univ} := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,hn⟩
  let R (x : Fin n) := Finset.univ.erase x
  let S : ℕ → Finset (Finset (Fin n)) := fun k =>
    if k = 0 then Finset.univ else if k = 1 then Finset.univ.filter (R i ⊆ ·) else {Finset.univ}
  have stage (X : Finset (Fin n)) : X ∈ S 1 ↔ R i ⊆ X := by simp [S]
  have goal (X : Finset (Fin n)) : X ∈ S 2 ↔ X = Finset.univ := by simp [S]
  have add (X : Finset (Fin n)) (U : Finset (Finset (Fin n))) (x : Fin n)
      (hx : X ∪ R x ∈ U) : q ≤ ∑ y ∈ U, parts n p True X y := by
    have card : (R x).card = n-1 := by simp [R]
    have h := supply hp hu X (R x) U hx
    rwa [card,show n-(n-1)=1 by omega,pow_one,← hq] at h
  have L : IsLadder (parts n p True) 2 S q 0 := by
    constructor
    · intro k hk X hx
      rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
      · simp [S]
      · rw [(goal X).mp hx]
        exact (stage _).mpr (Finset.subset_univ _)
    · intro k hk X hx
      rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
      · exact add X _ i ((stage _).mpr Finset.subset_union_right)
      · apply add X _ j
        rw [goal]
        apply Finset.eq_univ_of_forall
        intro a
        by_cases ha : a = j
        · have ne : j ≠ i := fun h => by have := congrArg Fin.val h; simp [i,j] at this
          exact Finset.mem_union_left _ ((stage X).mp hx (by simp [R,ha,ne]))
        · exact Finset.mem_union_right _ (by simp [R,ha])
    · intro k hk X hx
      rw [sub_zero]
      apply retained hp hu
      intro Y
      rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
      · simp [S]
      · exact (stage _).mpr (((stage X).mp hx).trans Finset.subset_union_left)
      · rw [goal,(goal X).mp hx]
        exact Finset.eq_univ_of_forall fun a => Finset.mem_union_left _ (Finset.mem_univ a)
  have z := ladder (stochastic n p hp hu True) h0 h1 le_rfl L m ∅ (by simp [S]) 2 le_rfl
  simpa [S] using z

lemma parameters {n : ℕ} (hn : 1 < n) {d : ℝ} (hd : 0 < d) :
    ∃ p q : ℝ, 0 < p ∧ p ≤ 1 ∧ q = p^(n-1)*(1-p) ∧ 0 ≤ q ∧ q ≤ 1 ∧
      ∃ m : ℕ, 1-d ≤ (1-(1-q)^m)^2 ∧ ((2*m:ℕ):ℝ)*p^n ≤ d := by
  let c := 2/d
  have hc : 0 < c := by unfold c; positivity
  let p := min (1/2 : ℝ) (d/(4*(c+1)))
  have hp : 0 < p := by unfold p; positivity
  have half : p ≤ 1/2 := min_le_left _ _
  have small : p * (4*(c+1)) ≤ d := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hu : p ≤ 1 := by linarith
  let q := p^(n-1)*(1-p)
  have hq : 0 < q := mul_pos (by positivity) (by linarith)
  have b := pow_le_one₀ hp.le hu (n:=n-1)
  have b0 : 0 ≤ p^(n-1) := by positivity
  have h1 : q ≤ 1 := by unfold q; nlinarith
  let m := ⌈c/q⌉₊
  have lower : c ≤ m*q := (div_le_iff₀ hq).mp (Nat.le_ceil _)
  have upper : (m:ℝ)*q ≤ c+1 := by
    have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (show 0 ≤ c/q by positivity)).le hq.le
    rw [add_mul, div_mul_cancel₀ _ hq.ne',one_mul] at h
    exact h.trans (by linarith)
  refine ⟨p,q,hp,hu,rfl,hq.le,h1,m,?_,?_⟩
  · have z : 0 ≤ 1-q := by linarith
    have z' : 0 ≤ (1-q)^m := by positivity
    have hm : c*(1-q)^m ≤ 1 := calc
      _ ≤ (1+q)^m * (1-q)^m := mul_le_mul_of_nonneg_right
        (le_trans (by linarith : c ≤ 1+(m:ℝ)*q) (one_add_mul_le_pow (by linarith) m)) z'
      _ ≤ 1 := by
        rw [← mul_pow]
        exact pow_le_one₀ (by positivity) (by nlinarith)
    have e : d*c = 2 := mul_div_cancel₀ _ hd.ne'
    nlinarith [mul_le_mul_of_nonneg_left hm hd.le, congrArg (· * (1-q)^m) e]
  · have e : p^n ≤ 2*p*q := by
      calc
        p^n = p * p^(n-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n)]
        _ ≤ 2*p*q := by unfold q; nlinarith [mul_nonneg (mul_nonneg hp.le b0)
                                               (by linarith : 0 ≤ 1-2*p)]
    push_cast
    calc
      _ ≤ (2*m:ℝ)*(2*p*q) := mul_le_mul_of_nonneg_left e (by positivity)
      _ = p * (4*((m:ℝ)*q)) := by ring
      _ ≤ p * (4*(c+1)) := by gcongr
      _ ≤ d := small
end OMA.Ladder261993

open OMA.Ladder261993
theorem OMA.solution : type_of% @OMA.S_mo_261993.main := by
  refine ⟨?_,?_,?_⟩
  · intro Ω f d P h n S p e hp hu he L m A ha
    exact ladder h hp hu he L m A ha n le_rfl
  · intro Ω f d P h L q hq g t A ha
    exact direct h L q hq g t A ha
  · intro n hn d hd
    obtain ⟨p,q,hp,hu,eq,h0,h1,m,l,r⟩ := parameters hn hd
    have w := stochastic n p hp.le hu False
    refine ⟨p,hp,hu,stochastic n p hp.le hu True,w,2*m,
      l.trans (two hn hp.le hu eq h0 h1 m),?_⟩
    refine le_trans (direct w {Finset.univ} (p^n) (by positivity) (instant p) (2*m) ∅ ?_) r
    intro he
    have h := Finset.mem_univ (⟨0,by omega⟩ : Fin n)
    rw [← Finset.mem_singleton.mp he] at h
    exact Finset.notMem_empty _ h
