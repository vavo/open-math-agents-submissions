import Pin
namespace OMA.S_oeis_a035312
variable {T : ℕ → ℕ → ℕ} {m H L N V : ℕ}

structure Run (T : ℕ → ℕ → ℕ) (m H L N V : ℕ) : Prop where
  away : 3 ≤ N
  cut : 100*m < L
  lower : ∀ i, N ≤ i → i ≤ V → L ≤ score T i
  large : ∀ i, N ≤ i → i ≤ V → 10*m < T (i-1) 0
  near : ∀ i, N ≤ i → i ≤ V → Near T m H i

variable (h : IsZorach T) (r : Run T m H L N V)
include h r
lemma pinned {v : ℕ} (a : N+H+2 ≤ v) (b : v ≤ V) (c : 20*score T v ≤ 21*L) :
    score T (v-3) ≤ score T v ∧ 10*T (v-1) 0 ≤ L ∧ 5*T v 0 ≥ 2*L := by
  have := r.away
  exact pin h (r.near v (by omega) b) (by omega) (r.large v (by omega) b)
    r.cut (fun u _ _ => r.lower u (by omega) (by omega)) c

lemma down {v t : ℕ} (a : N+H+2 ≤ t) (b : v ≤ V) (c : 20*score T v ≤ 21*L)
    (d : t ≤ v) (g : t%3 = v%3) : 20*score T t ≤ 21*L := by
  by_cases eq : t=v
  · rwa [eq]
  have p := pinned h r (by omega : N+H+2 ≤ v) b c
  exact down (v:=v-3) a (by omega) (by omega) (by omega) (by omega)
termination_by v

theorem climb (d v : ℕ) (a : N+H+5+d*(H+3) ≤ v) (b : v ≤ V)
    (c : 20*score T v ≤ 21*L) : d*L ≤ 10*T (v-2) 0 := by
  induction d generalizing v with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_mul] at a ⊢
    have pn := pinned h r (by omega : N+H+2 ≤ v) b c
    have cut := r.cut
    have away := r.away
    obtain ⟨i,j,k,iv,lag,ji,kj,e,_,hit⟩ := r.near (v-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ v)] at lag hit
    have li := r.lower i (by omega) (by omega)
    rcases e with rfl|rfl
    · have o := oldOne h kj ji
      simp only [rowFrom] at hit
      unfold score at li
      omega
    · have o := oldTwo h kj ji
      have : T (v-1) 1 = T (v-1) 0 + T (v-2) 0 := by
        simpa only [show v-2+1=v-1 by omega] using pascal h (Nat.zero_le (v-2))
      simp only [rowFrom,this] at hit
      let t := i + ((v-i)%3)
      have it : i ≤ t ∧ t ≤ i+2 ∧ t ≤ v ∧ t%3=v%3 := by unfold t;omega
      have cap := down h r (t:=t) (by omega) b c (by omega) (by omega)
      have high := ih t (by omega) (by omega) cap
      have p := pinned h r (by omega : N+H+2 ≤ t) (by omega) cap
      have q := pinned h r (by omega : N+H+2 ≤ t-3) (by omega) (by omega)
      rcases (show i=t ∨ i=t-1 ∨ i=t-2 by omega) with eq|eq|eq
      · rw [eq] at o hit;omega
      · rw [eq,show t-1-1=t-2 by omega,show t-1-2=t-3 by omega] at o; rw [eq] at hit
        omega
      · rw [eq,show t-2-1=t-3 by omega] at o; rw [eq] at hit
        omega
#print axioms climb
end OMA.S_oeis_a035312
