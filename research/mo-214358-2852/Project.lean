import Order

namespace OMA.S_mo_214358

variable {n d : ℕ} {op small : ℕ → ℕ → ℕ}
    (h : IsBadLaver n op) (s : IsBadLaver d small)
    (D : ∀ a b c, valid d a → valid d b → valid d c →
      small a (small b c) = small (small a b) (small a c))

include s D
theorem fixed {a : ℕ} (ha : valid d a) : small a d = d := by
  have hd := le_trans ha.1 ha.2
  by_cases eq : a = d
  · rw [eq,s.1 _ (Finset.mem_Icc.mpr ⟨hd,le_rfl⟩)]
  have lt := lt_of_le_of_ne ha.2 eq
  have e := D a d 1 ha ⟨hd,le_rfl⟩ ⟨le_rfl,hd⟩
  rw [s.1 _ (Finset.mem_Icc.mpr ⟨le_rfl,hd⟩),one s ha.1 lt] at e
  obtain ⟨l,u⟩ := above s _ ha.1 lt d hd le_rfl
  by_contra no
  have big := (above s (small a d) (by omega) (by omega) (a+1) (by omega) (by omega)).1
  omega

variable {r : ℕ → ℕ} (ok : ∀ i, valid n i → valid d (r i))
    (start : r 1 = 1) (finish : r n = d)
    (inc : ∀ i, 1 ≤ i → i < n → r (i+1) = r i % d + 1)

include h ok start finish inc
theorem hom_map (x : ℕ) (hx : valid n x) :
    ∀ y, valid n y → r (op x y) = small (r x) (r y) := by
  have vx := ok x hx
  have hd := le_trans vx.1 vx.2
  by_cases t : x = n
  · intro y hy
    rw [t,h.1 _ (Finset.mem_Icc.mpr hy),finish,s.1 _ (Finset.mem_Icc.mpr (ok _ hy))]
  have xn := lt_of_le_of_ne hx.2 t
  have first : r (x+1) = small (r x) 1 := by
    rw [inc _ hx.1 xn,s.2.1 _ (Finset.mem_Icc.mpr vx)]
  intro y
  induction y with
  | zero => intro hy; exact (Nat.not_succ_le_zero _ hy.1).elim
  | succ y ih =>
    rintro ⟨_,yn⟩
    by_cases z : y = 0
    · subst y
      rw [one h hx.1 xn,show 0+1 = 1 from rfl,start,first]
    have vy : valid n y := ⟨by omega,by omega⟩
    have up := inside h hx vy
    have ry := ok y vy
    have xx := (above h x hx.1 xn y vy.1 vy.2).1
    rw [next h hx.1 xn vy.1 (by omega),hom_map (op x y) up (x+1) ⟨by omega,by omega⟩,
      ih vy,first,inc y vy.1 (by omega)]
    by_cases last : r y = d
    · rw [last,Nat.mod_self, fixed s D vx,s.1 _ (Finset.mem_Icc.mpr
        (inside s vx (show valid d 1 from ⟨le_rfl,hd⟩)))]
    rw [Nat.mod_eq_of_lt (lt_of_le_of_ne ry.2 last),
      s.2.2 _ (Finset.mem_Icc.mpr vx) _ (Finset.mem_Icc.mpr ry) (lt_of_le_of_ne ry.2 last)]
termination_by n-x
decreasing_by omega

omit ok start finish inc in
theorem quotient (hd : 1 ≤ d) (hn : 1 ≤ n) (dvd : d ∣ n) :
    Projection n d op small (fun i => (i-1)%d + 1) := by
  have inRange : ∀ i, valid n i → valid d ((i-1)%d+1) := by
    intro i _
    exact ⟨by omega,Nat.mod_lt _ hd⟩
  have step : ∀ i, 1 ≤ i → i < n → (i+1-1)%d+1 = ((i-1)%d+1)%d+1 := by
    intro i lo _
    rw [Nat.mod_add_mod, Nat.sub_add_cancel lo,Nat.add_sub_cancel]
  have last : ∀ a, valid n a → n < a+d → n+((a-1)%d+1) = a+d := by
    rintro a ⟨pos,le⟩ lt
    have md := Nat.le_of_dvd hn dvd
    have dv : d ∣ n-d := Nat.dvd_sub dvd (dvd_refl _)
    have e : a-1 = (a+d-n-1)+(n-d) := by omega
    rw [e,Nat.add_mod, Nat.mod_eq_zero_of_dvd dv,Nat.add_zero ((a+d-n-1)%d),Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega : a+d-n-1 < d)]
    omega
  have fin : (n-1)%d+1 = d := Nat.add_left_cancel (last n ⟨hn,le_rfl⟩ (by omega))
  exact ⟨inRange,fun a b ha hb => hom_map h s D (r := fun i => (i-1)%d+1) inRange (by simp) fin step a ha b hb,last,D⟩

#print axioms quotient
end OMA.S_mo_214358
