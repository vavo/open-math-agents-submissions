import Cone

namespace OMA.S_mo_462058
variable {f g : Grid} {x y n : ℕ}

def Same (f g : Grid) := ∀ n : ℕ, walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0)
def paired (u : ℕ → ℕ → ℤ) (x y : ℕ) := u x y + u y x

lemma adj_pair (u : ℕ → ℕ → ℤ) (x y : ℕ) :
    adj (paired u) x y = paired (adj u) x y := by
  simp only [paired,adj]; split_ifs <;> omega

lemma odd_zero (f : Grid) (n : ℕ) :
    ∀ x y, (n+x+y)%2 = 1 → mass f n x y = 0 := by
  induction n with
  | zero =>
    intro x y h
    rw [base,if_neg (by simp; omega)]
  | succ n ih =>
    intro x y h
    rw [step, adj, ih (x+1) y (by omega), ih x (y+1) (by omega)]
    split_ifs <;> (try rw [ih (x-1) y (by omega)]) <;> (try rw [ih x (y-1) (by omega)]) <;> simp

def Near (x y i j : ℕ) : Prop :=
    (i=x+1 ∧ j=y) ∨ (i=x ∧ j=y+1) ∨ (i+1=x ∧ j=y) ∨ (i=x ∧ j+1=y)

lemma local_eq {u v : ℕ → ℕ → ℤ} {i j : ℕ} (h : Near x y i j)
    (le : ∀ a b, Near x y a b → v a b ≤ u a b) (e : adj u x y = adj v x y) :
    u i j = v i j := by
  unfold Near at *
  have ha := le (x+1) y (by omega)
  have hb := le x (y+1) (by omega)
  have hc : x ≠ 0 → v (x-1) y ≤ u (x-1) y := fun _ => le _ _ (by omega)
  have hd : y ≠ 0 → v x (y-1) ≤ u x (y-1) := fun _ => le _ _ (by omega)
  unfold adj at e
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    split_ifs at e <;> (try simp only [Nat.add_sub_cancel] at *) <;> omega

def EqualPair (f g : Grid) (x y : ℕ) :=
  ∀ n, paired (mass f n) x y = paired (mass g n) x y

lemma eq_cases (hg : Good f g) (h : y ≤ x) (eq : EqualPair f g x y) (n : ℕ) :
    paired (adj (mass f n)) x y = paired (adj (mass g n)) x y ∧
    (wt f y x < wt f x y → wt f x y = wt g x y → mass f (n+1) x y = mass g (n+1) x y) := by
  have hd := adj_dom (dominance hg n) h
  have h₀ := hg x y h
  have h₁ := wt_bound f x y
  have h₂ := wt_bound f y x
  specialize eq (n+1)
  simp only [paired, step] at eq ⊢
  unfold Dom at hd
  rcases h₀.2 with ⟨hc,hd'⟩|⟨hc,hd'⟩ <;>
    rw [← hc, ← hd'] at eq <;> simp only [← hc, ← hd'] <;>
    rcases (show wt f x y = 1 ∨ wt f x y = 2 by omega) with ha|ha <;>
    rcases (show wt f y x = 1 ∨ wt f y x = 2 by omega) with hb|hb <;>
    simp only [ha,hb] at eq ⊢ <;> omega

lemma pair_step (hg : Good f g) (h : y ≤ x) (eq : EqualPair f g x y)
    {i j : ℕ} (hij : Near x y i j) : EqualPair f g i j := by
  intro n
  apply local_eq hij
  · intro a b _
    unfold paired
    rcases le_total a b with h'|h'
    · have := dominance hg n b a h'; unfold Dom at this; omega
    · have := dominance hg n a b h'; unfold Dom at this; omega
  · rw [adj_pair,adj_pair]
    exact (eq_cases hg h eq n).1

lemma pair_all (hg : Good f g) (hs : Same f g) (h : y ≤ x) : EqualPair f g x y := by
  have e : EqualPair f g 0 0 := by
    intro n
    by_cases he : n%2=0
    · obtain ⟨m,rfl⟩ : ∃ m, n=2*m := ⟨n/2,by omega⟩
      unfold paired mass; rw [hs]
    · unfold paired; rw [odd_zero f n 0 0 (by omega), odd_zero g n 0 0 (by omega)]
  induction y with
  | zero =>
    induction x with
    | zero => exact e
    | succ x ih => exact pair_step hg (Nat.zero_le x) (ih (by omega)) (by unfold Near; omega)
  | succ y ih => exact pair_step hg (by omega : y ≤ x) (ih (by omega)) (by unfold Near; omega)

def Aligned (f g : Grid) (x y : ℕ) := ∀ n, mass f n x y = mass g n x y

lemma adj_agree (hg : Good f g) (h : y < x) (e : Aligned f g x y) (n : ℕ) :
    adj (mass f n) x y = adj (mass g n) x y ∧
      (wt f x y ≠ wt g x y → adj (mass g n) x y = 0) := by
  have hd := adj_dom (dominance hg n) h.le
  have h₀ := hg x y h.le
  have h₁ := wt_bound f x y
  have h₂ := wt_bound g x y
  specialize e (n+1)
  simp only [step] at e
  unfold Dom at hd
  rcases (show wt f x y = 1 ∨ wt f x y = 2 by omega) with ha|ha <;>
    rcases (show wt g x y = 1 ∨ wt g x y = 2 by omega) with hb|hb <;>
    rw [ha,hb] at e <;> omega

lemma align_step (hg : Good f g) (h : y < x) (e : Aligned f g x y)
    {i j : ℕ} (hij : Near x y i j) : Aligned f g i j := by
  intro n
  apply local_eq hij
  · intro a b hn
    exact (dominance hg n a b (by unfold Near at hn; omega)).2.2.1
  · exact (adj_agree hg h e n).1

lemma axis (hg : Good f g) (h : y < x) (e : Aligned f g x y) : Aligned f g 1 0 := by
  induction y with
  | succ y ih => exact ih (by omega) (align_step hg h e (by unfold Near; omega))
  | zero =>
    induction x with
    | zero => omega
    | succ x ih =>
      by_cases hx : x=0
      · subst x; exact e
      exact ih (by omega) (align_step hg h e (by unfold Near; omega))

lemma spread (hg : Good f g) (h : y < x) (e : Aligned f g 1 0) : Aligned f g x y := by
  induction y with
  | zero =>
    induction x with
    | zero => omega
    | succ x ih =>
      by_cases hx : x=0
      · subst x; exact e
      exact align_step hg (by omega : 0 < x) (ih (by omega)) (by unfold Near; omega)
  | succ y ih => exact align_step hg (by omega : y < x) (ih (by omega)) (by unfold Near; omega)

lemma mass_nonneg (hg : Good f g) (n i j : ℕ) : 0 ≤ mass g n i j := by
  rcases le_total j i with h|h
  · exact (dominance hg n i j h).1
  · exact (dominance hg n j i h).2.1

lemma reach (hg : Good f g) (x y : ℕ) : 0 < mass g (x+y) x y := by
  induction y with
  | zero =>
    induction x with
    | zero =>
      rw [Nat.add_zero, base, if_pos rfl]
      have := wt_bound g 0 0
      omega
    | succ x ih =>
      rw [Nat.add_zero, step]
      apply mul_pos (by have := wt_bound g (x+1) 0; omega)
      simp only [adj,Nat.succ_ne_zero,if_false,if_true,Nat.add_sub_cancel]
      have := mass_nonneg hg x (x+1+1) 0
      have := mass_nonneg hg x (x+1) (0+1)
      simp only [Nat.add_zero] at ih
      omega
  | succ y ih =>
    rw [Nat.add_succ, step]
    apply mul_pos (by have := wt_bound g x (y+1); omega)
    have := mass_nonneg hg (x+y) (x+1) (y+1)
    have := mass_nonneg hg (x+y) x (y+1+1)
    have := mass_nonneg hg (x+y) (x-1) (y+1)
    simp only [adj,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    split <;> omega

lemma equal_wt (hg : Good f g) (h : y < x) (e : Aligned f g 1 0) :
    wt f x y = wt g x y := by
  by_contra ne
  obtain ⟨n,hn⟩ : ∃ n, x+y=n+1 := ⟨x+y-1,by omega⟩
  have hp := reach hg x y
  rw [hn,step,(adj_agree hg h (spread hg h e) n).2 ne,mul_zero] at hp
  omega

lemma bool_eq {x y i j : ℕ} (e : wt f x y = wt g i j) : f (x,y) = g (i,j) := by
  unfold wt at e
  cases ha : f (x,y) <;> cases hb : g (i,j) <;> simp_all

theorem ordered_recovery (hg : Good f g) (hs : Same f g) :
    f = g ∨ ∀ v : Vertex, f v = g (v.2,v.1) := by
  by_cases ex : ∃ x y, y < x ∧ wt f y x < wt f x y ∧ wt f x y = wt g x y
  · obtain ⟨a,b,h,lt,eq⟩ := ex
    have e : Aligned f g a b := by
      intro n
      cases n with
      | zero => simp [base,show a ≠ 0 by omega]
      | succ n => exact (eq_cases hg h.le (pair_all hg hs h.le) n).2 lt eq
    have E := axis hg h e
    left
    funext ⟨x,y⟩
    apply bool_eq
    rcases lt_trichotomy y x with hy|hy|hy
    · exact equal_wt hg hy E
    · subst y; have := hg x x le_rfl; omega
    · have := equal_wt hg hy E; have := hg y x hy.le; omega
  · right
    rintro ⟨x,y⟩
    apply bool_eq
    change wt f x y = wt g y x
    rcases lt_trichotomy y x with hy|hy|hy
    · have := hg x y hy.le
      exact by by_contra h; exact ex ⟨x,y,hy,by omega,by omega⟩
    · subst y; have := hg x x le_rfl; omega
    · have := hg y x hy.le
      exact by by_contra h; exact ex ⟨y,x,hy,by omega,by omega⟩

#print axioms ordered_recovery
end OMA.S_mo_462058
