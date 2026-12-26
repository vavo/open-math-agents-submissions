import Escape
namespace Late
open OMA.S_oeis_a362373
variable {f : ℕ → ℕ} {n : ℕ}

def load (f : ℕ → ℕ) (n : ℕ) :=
  ((Finset.range n).filter fun j => n ≤ f j).card

def past (f : ℕ → ℕ) (n : ℕ) :=
  (Finset.range n).filter fun j => f j = n

theorem inflow (f : ℕ → ℕ) (n : ℕ) :
    load f (n+1) + (past f n).card = load f n + if n < f n then 1 else 0 := by
  let u := (Finset.range n).filter fun j => n+1 ≤ f j
  have eq : load f n = u.card + (past f n).card := by
    have split : (Finset.range n).filter (fun j => n ≤ f j) = u ∪ past f n := by
      ext j
      simp [u,past]
      omega
    have dis : Disjoint u (past f n) := by
      simp only [Finset.disjoint_left,u,past,Finset.mem_filter]
      intro j hj he
      omega
    unfold load
    rw [split, Finset.card_union_of_disjoint dis]
  have nx : load f (n+1) = u.card + if n < f n then 1 else 0 := by
    have no : n ∉ u := by simp [u]
    unfold load
    rw [Finset.range_add_one, Finset.filter_insert]
    change (if n+1 ≤ f n then insert n u else u).card = _
    change (if n+1 ≤ f n then insert n u else u).card = u.card + if n+1 ≤ f n then 1 else 0
    split
    · exact Finset.card_insert_of_notMem no
    · simp
  omega

theorem cap (hf : IsA362373 f) (pos : 0<n) (seen : ¬Fresh f n) :
    load f (n+1)+1 ≤ load f n ∧
    (load f (n+1)+1 = load f n → f n < 2*n) := by
  have old : ∃ i, i<n ∧ f i=n := not_not.mp seen
  have sum : f n = ∑ i ∈ past f n, i := (hf.2 n pos).1 old
  have nonempty : (past f n).Nonempty := by
    obtain ⟨i,hi,h⟩ := old
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,h⟩⟩
  have bound : f n < (past f n).card*n := by
    rw [sum]
    calc
      _ < ∑ _i ∈ past f n, n := Finset.sum_lt_sum_of_nonempty nonempty
        (fun i hi => Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      _ = _ := by simp
  have hp := Finset.card_pos.mpr nonempty
  have h := inflow f n
  by_cases one : (past f n).card = 1
  · rw [one,one_mul] at bound
    rw [if_neg (by omega : ¬n < f n)] at h
    omega
  by_cases two : (past f n).card = 2
  · rw [two] at bound
    split at h <;> omega
  split at h <;> omega
#print axioms cap
end Late
namespace Late
open OMA.S_oeis_a362373
variable {f : ℕ → ℕ} {n N : ℕ}

theorem one (f : ℕ → ℕ) (n : ℕ) :
    load f (n+1) ≤ load f n+1 ∧ (load f (n+1) = load f n+1 → n < f n) := by
  have h := inflow f n
  split at h <;> omega

theorem steady (hf : IsA362373 f) (pos : 0<N)
    (no : ∀ n ≥ N, ¬(Fresh f n ∧ Fresh f (n+1))) :
    ∃ b ≥ N, ∀ n ≥ b, load f (n+1+1) = load f n := by
  have mono (n : ℕ) (h : n ≥ N) : load f (n+1+1) ≤ load f n := by
    by_cases h₀ : Fresh f n
    · have h₁ : ¬Fresh f (n+1) := fun e => no n h ⟨h₀,e⟩
      have hl := (cap hf (by omega) h₁).1
      have := (one f n).1
      omega
    have hl := (cap hf (by omega) h₀).1
    have := (one f (n+1)).1
    omega
  classical
  let P := fun s => ∃ n ≥ N, load f n + load f (n+1) = s
  have ex : ∃ s, P s := ⟨_,N,le_rfl,rfl⟩
  obtain ⟨b,hb,eq⟩ := Nat.find_spec ex
  have stable (n : ℕ) (hn : b ≤ n) : load f n + load f (n+1) = Nat.find ex := by
    induction n,hn using Nat.le_induction with
    | base => exact eq
    | succ n hn ih =>
      have lower := Nat.find_min' ex (show P (load f (n+1)+load f (n+1+1)) from
        ⟨n+1, by omega, rfl⟩)
      have := mono n (by omega)
      omega
  exact ⟨b,hb,fun n hn => by
    have h := stable n hn
    have h' := stable (n+1) (by omega)
    omega⟩

theorem long_edge (hf : IsA362373 f) (pos : 0<n) (old : ¬Fresh f n)
    (eq : load f (n+1+1) = load f n) :
    Fresh f (n+1) ∧ f (n+1) = f n + (n+1) := by
  obtain ⟨lo,hi⟩ := cap hf pos old
  obtain ⟨up,big⟩ := one f (n+1)
  have small := hi (by omega)
  have large := big (by omega)
  have u : Fresh f (n+1) := by
    by_contra h
    have hl := (cap hf (by omega) h).1
    omega
  have step := (hf.2 (n+1) (by omega)).2 u
  rw [Nat.add_sub_cancel] at step
  split at step <;> exact ⟨u, by omega⟩
#print axioms steady
#print axioms long_edge
end Late
namespace Late
open OMA.S_oeis_a362373
theorem consecutive {f : ℕ → ℕ} (hf : IsA362373 f) (N : ℕ) :
    ∃ n ≥ N, Fresh f n ∧ Fresh f (n+1) := by
  by_contra! no
  have never (n : ℕ) (h : n ≥ N+1) : ¬(Fresh f n ∧ Fresh f (n+1)) :=
    fun e => no n (by omega) e.1 e.2
  obtain ⟨b,hb,e⟩ := steady hf (by omega : 0<N+1) never
  obtain ⟨m,hm,old⟩ : ∃ m ≥ b, ¬Fresh f m := by
    by_cases g : Fresh f b
    · exact ⟨b+1,by omega,fun h => never b hb ⟨g,h⟩⟩
    exact ⟨b,le_rfl,g⟩
  have even (j : ℕ) : ¬Fresh f (m+2*j) ∧ load f (m+2*j) = load f m := by
    induction j with
    | zero => simpa using old
    | succ j ih =>
      have eq := e (m+2*j) (by omega)
      have h := long_edge hf (by omega) ih.1 eq
      rw [show m+2*(j+1)=m+2*j+1+1 by omega]
      exact ⟨fun g => never _ (by omega) ⟨h.1,g⟩, eq.trans ih.2⟩
  let L := load f m + 1
  obtain ⟨a,ha⟩ := escape hf (2*L)
  let T := m + 2*(a+L)
  let v := fun j => m+2*(a+j)+1
  have le : Finset.image v (Finset.range L) ⊆
      (Finset.range T).filter (fun j => T ≤ f j) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    replace hj := Finset.mem_range.mp hj
    have h := (long_edge hf (by omega) (even (a+j)).1 (e _ (by omega))).2
    have h' := ha (m+2*(a+j)) (by omega)
    unfold v T
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega⟩
  have count : (Finset.image v (Finset.range L)).card ≤ load f T :=
    Finset.card_le_card le
  have inj : Function.Injective v := by
    intro i j h
    unfold v at h
    omega
  rw [Finset.card_image_of_injective _ inj,Finset.card_range] at count
  have eq : load f T = load f m := (even (a+L)).2
  unfold L at count
  omega
#print axioms consecutive
end Late
