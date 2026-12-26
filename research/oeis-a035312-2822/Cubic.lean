import Length
import Count
namespace OMA.S_oeis_a035312
variable {T : ℕ → ℕ → ℕ} {m H N V U : ℕ}

theorem cubic (h : IsZorach T) (away : 3 ≤ N)
    (large : ∀ i, N ≤ i → i ≤ V → 10*m < T (i-1) 0)
    (near : ∀ i, N ≤ i → i ≤ V → Near T m H i)
    (bound : ∀ i ≤ V, T i 0 ≤ U)
    (d : ℕ) (big : 100*(m+1) ≤ d) (width : N+2*d*(H+5) ≤ V) :
    d^3 ≤ 7056*U := by
  let L := d*d/20
  have sq : 100*d ≤ d*d := Nat.mul_le_mul_right d (by omega)
  have ll : 100*m < L := by unfold L;omega
  have r : Run T m H L (N+d*H) V := by
    refine ⟨by omega,ll,?_,fun i _ _ => large i (by omega) (by omega),
      fun i _ _ => near i (by omega) (by omega)⟩
    intro i hi iv
    have small : ∀ w ≥ N, w ≤ V → Short T m H w ∧ 10*m < T (w-1) 0 := by
      intro w wn wv
      obtain ⟨a,j,k,p,q,b,c,e,_,u⟩ := near w wn wv
      exact ⟨⟨a,j,k,p,q,b,c,e,u⟩,large w wn wv⟩
    have g := quadratic h (by omega : 1 ≤ N) small i d iv hi
    have t := Nat.mul_le_mul_left d big
    unfold L
    nlinarith [Nat.div_mul_le_self (d*d) 20]
  have b := length_bound h r bound
  have w : d*(H+5) ≤ V-(N+d*H) := by
    have : N+d*H+d*(H+5) ≤ V := by nlinarith
    omega
  have s : d*L ≤ 336*U := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < H+5)
    calc
      (H+5)*(d*L) = d*(H+5)*L := by ring
      _ ≤ (V-(N+d*H))*L := Nat.mul_le_mul_right _ w
      _ ≤ _ := by convert b using 1;ring
  have c : d*d ≤ 21*L := by unfold L;omega
  have := Nat.mul_le_mul_left d c
  nlinarith
#print axioms cubic
end OMA.S_oeis_a035312
