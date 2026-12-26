import Run
open OMA.S_oeis_a394514 A394514F
namespace Departure

def emptyBand (h i : ℕ) := ∀ v ∈ terms i, v ≤ h ∨ term i ≤ v

theorem stepBand {i h d : ℕ} (b : emptyBand h i) (low : term (i+1) ≤ h)
    (hd : 1 < d) (dy : d ∣ term (i+1)) (g : h+d < term i) :
    term (i+2) < term i ∧ term i ≤ term (i+2)+d ∧ emptyBand h (i+2) := by
  let v := d * ((term i-1)/d)
  have bounds : h < v ∧ v < term i ∧ term i ≤ v+d := by
    have := Nat.mod_add_div (term i-1) d
    have := Nat.mod_lt (term i-1) (by omega : 0 < d)
    unfold v;omega
  have hn : v ∉ terms (i+1) := by
    intro he
    change v ∈ term (i+1) :: terms i at he
    have := b _ ((List.mem_cons.mp he).resolve_left (by omega))
    omega
  obtain ⟨a,c⟩ := descend (tripleAt i) (by omega : 0 < v) bounds.2.1 hn
    (link hd (dvd_mul_right d _) dy (by omega))
  refine ⟨c,by omega,?_⟩
  intro w hw
  change w ∈ term (i+2) :: term (i+1) :: terms i at hw
  rw [List.mem_cons,List.mem_cons] at hw
  rcases hw with e|e|e
  · omega
  · omega
  · have := b _ e
    omega

theorem slow {h D n i : ℕ} (b : emptyBand h i) (g : h+n*D < term i)
    (lows : ∀ k < n, term (i+2*k+1) ≤ h)
    (small : ∀ k < n, ∃ d, 1 < d ∧ d ≤ D ∧ d ∣ term (i+2*k+1)) :
    h < term (i+2*n) ∧ term i ≤ term (i+2*n)+n*D := by
  induction n generalizing i with
  | zero => simp_all
  | succ n ih =>
    obtain ⟨d,a,c,e⟩ := small 0 (by omega)
    rw [Nat.succ_mul n D] at g ⊢
    obtain ⟨_,f,t⟩ := stepBand b (lows 0 (by omega)) a e (by omega)
    have idx (k : ℕ) : i+2+2*k=i+2*(k+1) := by omega
    obtain ⟨r,s⟩ := ih (i:=i+2) t (by omega)
      (fun k hk => by rw [idx]; exact lows _ (by omega))
      (fun k hk => by rw [idx]; exact small _ (by omega))
    rw [idx] at r s
    exact ⟨r,by omega⟩

theorem primeReturn {h D n i : ℕ} (b : emptyBand h i) (g : h+n*D < term i)
    (sq : h ≤ D^2) (lows : ∀ k < n, term (i+2*k+1) ≤ h)
    (r : term (i+2*n) ≤ h) :
    ∃ k < n, (term (i+2*k+1)).Prime ∧ D < term (i+2*k+1) := by
  by_contra! no
  apply (not_lt.mpr r)
  apply (slow b g lows _).1
  intro k hk
  let y := term (i+2*k+1)
  have hy : 2 ≤ y := (inv _).2.2.1
  by_cases p : y.Prime
  · exact ⟨y,hy,no k hk p,dvd_refl _⟩
  refine ⟨y.minFac,(Nat.minFac_prime (by omega)).one_lt,?_,Nat.minFac_dvd y⟩
  by_contra! gt
  have low : y ≤ h := lows k hk
  have := Nat.minFac_sq_le_self (by omega : 0 < y) p
  have := Nat.pow_lt_pow_left gt (by decide : 2 ≠ 0)
  omega
end Departure
#print axioms Departure.primeReturn
