import Shadow
namespace OMA.S_oeis_a055190

theorem past {b v : ℕ} (hv : 4 < v) (h : 0 < C b v) : ∃ w, v < C b w := by
  induction b with
  | zero =>
    have : v ∈ written 0 := List.count_pos_iff.mp h
    simp [written] at this
    omega
  | succ b ih =>
    by_cases old : 0 < C b v
    · obtain ⟨w,hw⟩ := ih old
      exact ⟨w,Nat.lt_of_lt_of_le hw (mono (by omega))⟩
    rw [update,if_neg old] at h
    have hit : 0 < R b v := by omega
    unfold R at hit
    obtain ⟨w,_,e⟩ := List.mem_map.mp (List.count_pos_iff.mp hit)
    exact ⟨w,by rw [← e];exact growth (by omega)⟩

theorem recordFresh {b p : ℕ} (hb : 4 ≤ b) (hp : ∀ w, C b w ≤ C b p) :
    Fresh b (C b p) ∧ 4 < C b p := by
  have seed (t : ℕ) : t < C t 4 := by
    induction t with
    | zero => simp [C,written]
    | succ t ih => have := growth (show 0 < C t 4 by omega); omega
  have hv : 4 < C b p := by have := seed b; have := hp 4; omega
  refine ⟨⟨?_,?_⟩,hv⟩
  · by_contra ne
    obtain ⟨w,hw⟩ := past hv (Nat.pos_of_ne_zero ne)
    have := hp w
    omega
  · have mem : p ∈ written b := List.count_pos_iff.mp (show 0 < C b p by omega)
    unfold R
    exact List.count_pos_iff.mpr (List.mem_map.mpr ⟨p,by simp [mem],rfl⟩)

def Peaks (H S : ℕ → ℕ) : Prop :=
  ∀ t, ∃ p q, p ≠ q ∧ H t = C (t+4) p ∧ S t = C (t+4) q ∧
    (∀ w, C (t+4) w ≤ H t) ∧ (∀ w, w ≠ p → C (t+4) w ≤ S t)

theorem lag {H S : ℕ → ℕ} (peaks : Peaks H S) {m : ℕ} (hm : 1 < m)
    (miss : ∀ t, m ∉ written t) (t : ℕ) : H t ≤ S (t+(m-1)) := by
  obtain ⟨p,_,_,e,_,hp,_⟩ := peaks t
  obtain ⟨q,_,_,_,_,_,hq⟩ := peaks (t+(m-1))
  rw [e] at hp ⊢
  obtain ⟨hf,hv⟩ := recordFresh (by omega) hp
  by_contra bad
  have low (w : ℕ) (ne : w ≠ q) : C (t+4+(m-1)) w < C (t+4) p := by
    rw [show t+4+(m-1)=t+(m-1)+4 by omega]
    have := hq w ne
    omega
  have e' := shadow hf hm rfl (by omega) (fun w _ ne => low w ne) miss
  by_cases h : p = q
  · subst q
    have := growth (show 0 < C (t+4) p by omega)
    have le : C (t+4+1) p ≤ C (t+4+(m-1)) p := mono (by omega)
    omega
  · have := low p h
    have le : C (t+4) p ≤ C (t+4+(m-1)) p := mono (by omega)
    omega

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => total f k + f k

theorem gapSum {H S : ℕ → ℕ} (peaks : Peaks H S) {m : ℕ} (hm : 1 < m)
    (miss : ∀ t, m ∉ written t) (t : ℕ) :
    total (fun i => H i - S i) (t+(m-1)) ≤ (m-1) * H (t+(m-1)) := by
  let d := m-1
  have le (i : ℕ) : S i ≤ H i := by
    obtain ⟨_,q,_,_,e,h,_⟩ := peaks i
    rw [e]
    exact h q
  have add (i : ℕ) : total (fun j => H j - S j) i + total S i = total H i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      simp only [total]
      have := le i
      omega
  have off (i : ℕ) : total H i ≤ total S (i+d) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      rw [show i+1+d=i+d+1 by omega,total,total]
      have e : H i ≤ S (i+d) := lag peaks hm miss i
      omega
  have tail (k : ℕ) (hk : k ≤ d) : total H (t+k) ≤ total H t + k * H (t+d) := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨p,_,_,e,_,_,_⟩ := peaks (t+k)
      obtain ⟨_,_,_,_,_,hi,_⟩ := peaks (t+d)
      have bound : H (t+k) ≤ H (t+d) := by
        rw [e]
        exact Nat.le_trans (mono (by omega)) (hi p)
      rw [show t+(k+1)=t+k+1 by omega,total,Nat.succ_mul]
      have := ih (by omega)
      omega
  have := add (t+d)
  have := off t
  have := tail d (Nat.le_refl _)
  change total (fun i => H i - S i) (t+d) ≤ d * H (t+d)
  omega

#print axioms lag
#print axioms gapSum
end OMA.S_oeis_a055190

namespace OMA.S_oeis_a055190

theorem winner (f : ℕ → ℕ) (allowed : ℕ → Prop) (a : ℕ) (ha : allowed a)
    (l : List ℕ) : ∃ p, allowed p ∧ ∀ w ∈ l, allowed w → f w ≤ f p := by
  classical
  induction l with
  | nil => exact ⟨a,ha,by simp⟩
  | cons x l ih =>
    obtain ⟨p,hp,h⟩ := ih
    by_cases e : allowed x ∧ f p < f x
    · refine ⟨x,e.1,?_⟩
      intro w hw hw'
      rcases List.mem_cons.mp hw with rfl|mem
      · omega
      · have := h w mem hw';omega
    · refine ⟨p,hp,?_⟩
      intro w hw hw'
      rcases List.mem_cons.mp hw with rfl|mem
      · exact Nat.le_of_not_gt (fun g => e ⟨hw',g⟩)
      · exact h w mem hw'

theorem existsPeaks : ∃ H S, Peaks H S := by
  have pick (t : ℕ) : ∃ p q, p ≠ q ∧
      (∀ w, C (t+4) w ≤ C (t+4) p) ∧ (∀ w, w ≠ p → C (t+4) w ≤ C (t+4) q) := by
    obtain ⟨p,_,hp⟩ := winner (C (t+4)) (fun _ => True) 0 trivial (written (t+4))
    obtain ⟨q,ne,hq⟩ :=
      winner (C (t+4)) (fun x => x ≠ p) (p+1) (by simp) (written (t+4))
    refine ⟨p,q,Ne.symm ne,?_,?_⟩
    · intro w
      by_cases h : 0 < C (t+4) w
      · exact hp w (List.count_pos_iff.mp h) trivial
      · omega
    · intro w hw
      by_cases h : 0 < C (t+4) w
      · exact hq w (List.count_pos_iff.mp h) hw
      · omega
  let p := fun t => Classical.choose (pick t)
  let q := fun t => Classical.choose (Classical.choose_spec (pick t))
  refine ⟨fun t => C (t+4) (p t),fun t => C (t+4) (q t),?_⟩
  intro t
  have h := Classical.choose_spec (Classical.choose_spec (pick t))
  exact ⟨p t,q t,h.1,rfl,rfl,h.2⟩

#print axioms existsPeaks
end OMA.S_oeis_a055190

namespace OMA.S_oeis_a055190

theorem coverage (H S : ℕ → ℕ) (peaks : Peaks H S)
    (large : ∀ k : ℕ, ∃ n, k * H (n+k) < total (fun i => H i - S i) (n+k)) :
    ∀ m : ℕ, 1 ≤ m → ∃ t, m ∈ written t := by
  intro m hm
  by_cases one : m = 1
  · subst m
    exact ⟨1,by decide⟩
  obtain ⟨n,hn⟩ := large (m-1)
  by_contra no
  have miss : ∀ t, m ∉ written t := fun t h => no ⟨t,h⟩
  have := gapSum peaks (by omega : 1 < m) miss n
  omega

#print axioms coverage
end OMA.S_oeis_a055190
