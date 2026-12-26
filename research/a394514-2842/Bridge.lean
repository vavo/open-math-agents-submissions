import Run
open OMA.S_oeis_a394514
namespace Departure
theorem barrier {p i j n : ℕ}
    (hp : 1 < p)
    (hs : ∀ r < n, p ∣ term (i+2*r+1))
    (hj : i+2*n < j) (hw : p ∣ term j) (hz : term (i+2*n) < term j) :
    term i < term j := by
  induction n generalizing i with
  | zero => exact hz
  | succ n ih =>
    have a := hs 0 (by omega)
    change p ∣ term (i+1) at a
    apply jump hp a (by omega : i+2 < j) hw
    apply ih (i:=i+2)
    · intro r hr
      rw [show i+2+2*r+1=i+2*(r+1)+1 by omega]
      exact hs _ (by omega)
    · omega
    · rwa [show i+2+2*n=i+2*(n+1) by omega]

theorem separation {p i n : ℕ}
    (hp : 1 < p)
    (hs : ∀ r ≤ n, p ∣ term (i+2*r+1))
    (up : term (i+2*n) < term (i+2*n+1)) :
    term i < term (i+2*n+1) :=
  barrier hp (n:=n) (fun r hr => hs r hr.le) (by omega) (hs n le_rfl) up
theorem runway {m p i n : ℕ} (hm : omitted m) (pos : 0 < m)
    (hp : 1 < p) (hd : p ∣ m) (hx : m < term i)
    (hs : ∀ r < n, p ∣ term (i+2*r+1)) :
    m < term (i+2*n) ∧ term (i+2*n)+n ≤ term i := by
  induction n with
  | zero => exact ⟨hx,le_rfl⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih fun r hr => hs r (by omega)
    obtain ⟨c,d⟩ := decline hm pos hp hd (hs n (by omega)) a
    rw [show i+2*(n+1)=i+2*n+2 by omega]
    omega
end Departure
#print axioms Departure.separation
#print axioms Departure.runway
