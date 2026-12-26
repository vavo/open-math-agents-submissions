import Restart
open OMA.S_oeis_a088643 (row next build)
open OMA.R_oeis_a088643_R3
namespace Orbit

def Hit (n i x : ℕ) (P : ℕ → Prop) :=
  ∃ pre : List ℕ, build n i [n] = pre ++ [x] ∧ ∀ z, z ∈ pre ↔ P z

lemma advance {n i x y : ℕ} {P : ℕ → Prop} (s : Hit n i x P)
    (h : 0 < y) (up : y < n) (fresh : ¬P y) (dif : y ≠ x)
    (hp : (y+x).Prime) (best : ∀ z, y < z → z < n → (z+x).Prime → P z ∨ z=x) :
    Hit n (i+1) y (fun z => P z ∨ z=x) := by
  obtain ⟨pre,hr,m⟩ := s
  have go : next n (pre ++ [x]) = some y := by
    refine next_of_largest h up ?_ ?_ ?_
    · simp [m,fresh,dif]
    · simpa using hp
    · simpa [m] using best
  refine ⟨pre ++ [x],?_,by simp [m]⟩
  rw [build_add,hr]
  simp [build,go]

lemma same {n i j x : ℕ} {P Q : ℕ → Prop} (s : Hit n i x P) (eq : i=j)
    (e : ∀ z, P z ↔ Q z) : Hit n j x Q := by
  obtain ⟨l,h,m⟩ := s
  exact ⟨l,eq ▸ h,fun z => (m z).trans (e z)⟩

def Used (a b i z : ℕ) := ∃ t < i, z=a-4*t ∨ z=b+4*t

-- A stride-four analogue of the twin-prime trace of A088643.R3.
lemma walk {n i a b p : ℕ} {P : ℕ → Prop}
    (start : Hit n i a P) (sum : a+b=p) (odd : p%2=1)
    (hp : p.Prime) (hq : (p-4).Prime)
    (cap : ∀ q, q.Prime → q < 2*n → q ≤ p)
    (gap : ∀ q, q.Prime → q < p → q ≤ p-4)
    (an : a ≤ n) (bp : 0 < b)
    (k : ℕ) (lo : 4*k < a) (hi : b+4*k ≤ n+3)
    (clean : ∀ t < k, ¬P (a-4*(t+1)) ∧ ¬P (b+4*t)) :
    Hit n (i+2*k) (a-4*k) (fun z => P z ∨ Used a b k z) := by
  induction k with
  | zero => simpa [Hit,Used] using start
  | succ k ih =>
    have s := ih (by omega) (by omega) (fun t ht => clean t (by omega))
    obtain ⟨ca,cb⟩ := clean k (by omega)
    have m := advance (y:=b+4*k) s (by omega) (by omega) (by
      rintro (h|⟨j,hj,e⟩)
      · exact cb h
      · omega) (by omega) (by rwa [show b+4*k+(a-4*k)=p by omega]) (by
      intro z l u pr
      have := cap _ pr (by omega)
      omega)
    have q := advance (y:=a-4*(k+1)) m (by omega) (by omega) (by
      rintro ((h|⟨j,hj,e⟩)|e)
      · exact ca h
      · omega
      · omega) (by omega) (by rwa [show a-4*(k+1)+(b+4*k)=p-4 by omega]) (by
      intro z l u pr
      have := cap _ pr (by omega)
      by_cases line : z+(b+4*k)=p
      · exact Or.inl (Or.inr (by omega))
      have := gap _ pr (by omega)
      omega)
    apply same q (by omega)
    intro z
    have add : Used a b (k+1) z ↔ Used a b k z ∨ z=a-4*k ∨ z=b+4*k := by
      unfold Used
      constructor
      · rintro ⟨t,h,e⟩
        by_cases lt : t < k
        · exact Or.inl ⟨t,lt,e⟩
        · exact Or.inr (by omega)
      · rintro (l|r)
        · obtain ⟨t,h,e⟩ := l
          exact ⟨t,by omega,e⟩
        · exact ⟨k,by omega,r⟩
    rw [add,or_assoc,or_assoc]
end Orbit
#print axioms Orbit.walk
