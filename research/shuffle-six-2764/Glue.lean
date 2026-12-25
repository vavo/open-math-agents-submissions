import Eight

namespace Cut
open List
variable {p r q u v w s : W}

/-- The first subsequence is ahead by q when we stop at the end of w. -/
def Ahead (w q : W) := ∃ t : W, Deal (t ++ q) t w

lemma Deal.rev (h : Deal u v w) : Deal u.reverse v.reverse w.reverse := by
  induction h with
  | nil => exact .nil
  | left a _ ih => simpa using ih.add (L [a])
  | right a _ ih => simpa using ih.add (R [a])

lemma Ahead.close (h : Ahead p q) (g : Ahead r.reverse q.reverse) :
    IsShuffleSquare (p ++ r) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := g
  apply Deal.square (l:=a ++ (q ++ b.reverse))
  simpa only [reverse_append, reverse_reverse, append_assoc] using ha.add hb.rev.flip

lemma Ahead.insert (h : Ahead u q) (g : Ahead v.reverse q.reverse)
    (t : W) (hc : q ++ t = t ++ q) :
    IsShuffleSquare (u ++ (t ++ t) ++ v) := by
  apply Ahead.close _ g
  obtain ⟨a, ha⟩ := h
  refine ⟨a ++ t, ?_⟩
  simpa only [append_nil, nil_append, append_assoc, hc] using ha.add ((L t).add (R t))

lemma Ahead.insertPairs (h : Ahead u (replicate n x))
    (g : Ahead v.reverse (replicate n x).reverse) (m : ℕ) :
    IsShuffleSquare (u ++ replicate (2*m) x ++ v) := by
  rw [show 2*m = m+m by omega,replicate_add]
  apply h.insert g
  rw [← replicate_add, ← replicate_add, Nat.add_comm]

/-- Either orientation of the unrotated piece can supply the matching queue. -/
def Join (p r : W) : Prop := ∃ v : W, r ~r v ∧ ∃ q : W,
    (Ahead p q ∧ Ahead v.reverse q.reverse) ∨ (Ahead v q ∧ Ahead p.reverse q.reverse)

lemma Join.solve (h : Join p r) (hs : Loose p r w) : Sol w := by
  obtain ⟨v,hv,q,h1|h2⟩ := h
  · exact hs v hv (.inl (h1.1.close h1.2))
  · exact hs v hv (.inr (h2.1.close h2.2))

lemma solveFromJoin (h : ∃ p r : W, w = p ++ r ∧ (Join p r ∨ Join r p)) : Sol w := by
  obtain ⟨p,r,rfl,h1|h2⟩ := h
  · exact h1.solve (looseLeft p r)
  · exact h2.solve (looseRight r p)

lemma sel_deal (w : W) (f : ℕ → Prop) : Deal (sel w f) (sel w (fun i => ¬f i)) w := by
  classical
  induction w generalizing f with
  | nil => exact .nil
  | cons a w ih =>
    rw [sels, sels]
    by_cases h : f 0
    · simpa [h] using Deal.left a (ih (fun i => f (i+1)))
    · simpa [h] using Deal.right a (ih (fun i => f (i+1)))

lemma extract (h : IsShuffleSquare w) : ∃ t, Deal t t w := by
  classical
  obtain ⟨s,hs⟩ := h
  let f := fun i => i ∈ s
  have he (S : Finset ℕ) (g : ℕ → Prop) (ht : ∀ i < w.length, i ∈ S ↔ g i) :
      pick w S = sel w g := by
    unfold pick sel
    congr 1
    apply List.filter_congr
    intro x hx
    simp [ht _ (List.mem_range.mp hx)]
  rw [he s f (by simp [f]), he _ (fun i => ¬f i) (by simp [f]; grind)] at hs
  have hd := sel_deal w f
  rw [hs] at hd
  exact ⟨_, hd⟩

lemma partition {a b : W} (h : Deal a b w) (he : w = u ++ v) :
    ∃ l r i j, a = l ++ i ∧ b = r ++ j ∧ Deal l r u ∧ Deal i j v := by
  induction u generalizing a b w with
  | nil => subst w; exact ⟨[],[],a,b,rfl,rfl,.nil,h⟩
  | cons x u ih =>
    subst w
    cases h with
    | left _ h1 =>
      obtain ⟨l,r,i,j,rfl,rfl,ha,hb⟩ := ih h1 rfl
      exact ⟨x::l,r,i,j,rfl,rfl,.left x ha,hb⟩
    | right _ h1 =>
      obtain ⟨l,r,i,j,rfl,rfl,ha,hb⟩ := ih h1 rfl
      exact ⟨l,x::r,i,j,rfl,rfl,.right x ha,hb⟩

theorem square_iff (u v : W) :
    IsShuffleSquare (u++v) ↔ ∃ q, Ahead u q ∧ Ahead v.reverse q.reverse := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := extract h
    obtain ⟨l,r,i,j,hl,hr,ha,hb⟩ := partition ht (show u++v = u++v from rfl)
    rcases append_eq_append_iff.mp (hl.symm.trans hr) with ⟨q,rfl,rfl⟩|⟨q,rfl,rfl⟩
    · exact ⟨q, ⟨l, ha.flip⟩, j.reverse, by simpa using hb.rev⟩
    · exact ⟨q, ⟨r, ha⟩, i.reverse, by simpa using hb.rev.flip⟩
  · rintro ⟨q,h,g⟩
    exact h.close g

lemma joinLeft (hr : r ~r v) (h : IsShuffleSquare (p ++ v)) : Join p r := by
  obtain ⟨q,hq⟩ := (square_iff _ _).mp h
  exact ⟨v,hr,q,Or.inl hq⟩
lemma joinRight (hr : r ~r v) (h : IsShuffleSquare (v ++ p)) : Join p r := by
  obtain ⟨q,hq⟩ := (square_iff _ _).mp h
  exact ⟨v,hr,q,Or.inr hq⟩

theorem sol_iff (w : W) : Sol w ↔ ∃ p r : W, w = p ++ r ∧ (Join p r ∨ Join r p) := by
  refine ⟨?_,solveFromJoin⟩
  rintro ⟨a,b,c,rfl,σ,h⟩
  have hn01 : σ 0 ≠ σ 1 := fun he => by have := σ.injective he; contradiction
  have hn12 : σ 1 ≠ σ 2 := fun he => by have := σ.injective he; contradiction
  have hn02 : σ 0 ≠ σ 2 := fun he => by have := σ.injective he; contradiction
  have cases3 :
      (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2) ∨ (σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1) ∨
      (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2) ∨ (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∨
      (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1) ∨ (σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0) := by omega
  have hx : IsShuffleSquare (![a,b,c] (σ 0) ++ (![a,b,c] (σ 1) ++ ![a,b,c] (σ 2))) := by
    simpa [List.ofFn_succ] using h
  clear h
  rcases cases3 with ⟨h0,h1,h2⟩|⟨h0,h1,h2⟩|⟨h0,h1,h2⟩|⟨h0,h1,h2⟩|⟨h0,h1,h2⟩|⟨h0,h1,h2⟩ <;>
    rw [h0,h1,h2] at hx
  · exact ⟨a,b++c,append_assoc _ _ _,.inl (joinLeft (IsRotated.refl _) hx)⟩
  · exact ⟨a,b++c,append_assoc _ _ _,.inl (joinLeft isRotated_append hx)⟩
  · refine ⟨a++b,c,rfl,.inr (joinRight isRotated_append ?_)⟩
    rw [append_assoc]; exact hx
  · refine ⟨a,b++c,append_assoc _ _ _,.inl (joinRight (IsRotated.refl _) ?_)⟩
    rw [append_assoc]; exact hx
  · exact ⟨a++b,c,rfl,.inr (joinLeft (IsRotated.refl _) hx)⟩
  · exact ⟨a++b,c,rfl,.inr (joinLeft isRotated_append hx)⟩

#print axioms sol_iff
#print axioms Ahead.insertPairs
end Cut
