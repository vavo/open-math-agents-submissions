import Window
namespace OMA.S_oeis_a375345

lemma flat_gap {n i j p : ℕ} (le : i ≤ j) (hj : j < n) (hp : 1 < p)
    (same : total n i = total n j) (dv : p ∣ total n j) :
    j-i < p - (n-(j+1))%p := by
  let r := n-(j+1)
  let d := p - r%p
  have dm := Nat.mod_lt r (show p>0 by omega)
  have pos : 0 < d := Nat.sub_pos_of_lt dm
  have mult : p ∣ r+d := by
    have eq := Nat.mod_add_div r p
    exact ⟨r/p+1, by rw [Nat.mul_add,Nat.mul_one];unfold d;omega⟩
  change j-i < d
  by_contra h
  let k := j-d
  have ik : i ≤ k := by unfold k;omega
  have kj : k+1 ≤ j := by unfold k;omega
  have ck : n-(k+1) = r+d := by unfold r k;omega
  have low := flat (n:=n) ik (by omega)
  have up := flat (n:=n) kj hj
  have inc := step_total (by omega : k+1 < n)
  have pos' := lower (by omega : k+1 < n)
  have eq : total n j = total n k := by omega
  rw [eq,total,ck] at dv
  have bdiv : p ∣ b n k := by simpa using Nat.dvd_sub dv mult
  have jumpdiv : p ∣ jump n k := Nat.dvd_gcd bdiv (by rwa [ck])
  have := Nat.le_of_dvd pos' jumpdiv
  omega

theorem predecessor {n j p : ℕ} (hj : j < n) (hp : 1 < p)
    (dv : p ∣ total n j) (small : p*p ≤ total n j)
    (reach : 5*(n-(j+1)) ≤ total n j) :
    let r := n-(j+1)
    ∃ d h : ℕ, 1 ≤ d ∧ d ≤ p - r%p ∧ 1 < h ∧ h%2=1 ∧
      h ∣ total n j + 1 ∧ h ∣ r+d ∧ h ∣ 5*(r+d)-(total n j + 1) := by
  let r := n-(j+1)
  rcases last_event hj with no|⟨i,l,g,h⟩
  · have gap := flat_gap (Nat.zero_le j) hj hp no.symm dv
    have st : total n 0 = n + (n-1) := rfl
    have ne : p ≠ 2 := by
      intro peq
      rw [peq,no,st] at dv
      omega
    have big := Nat.mul_le_mul_right p (show 3 ≤ p by omega)
    by_cases eq : p = 3
    · rw [eq] at small; omega
    have big' := Nat.mul_le_mul_right p (show 4 ≤ p by omega)
    omega
  have eq := h (i+1) (by omega) l
  have mul := step_total (by omega : i+1 < n)
  rw [eq] at mul
  have dvT : jump n i ∣ total n j + 1 := by
    rw [mul]; exact Nat.dvd_add (divides n i) (dvd_refl _)
  have dvR : jump n i ∣ r+(j-i) := by
    rw [show r+(j-i) = n-(i+1) by unfold r;omega]
    exact Nat.gcd_dvd_right _ _
  have gap := flat_gap l hj hp eq dv
  have odd : jump n i % 2 = 1 := by
    by_contra ev
    have mult := dvd_trans (by omega : 2 ∣ jump n i) (divides n i)
    have z := (run (n:=n) (Nat.zero_le i) (by omega)).2
    rw [b] at z
    unfold total at mult
    omega
  exact ⟨j-i,jump n i,by omega,by omega,g,odd,dvT,dvR,
    Nat.dvd_sub (dvd_mul_of_dvd_right dvR _) dvT⟩

theorem neighbor {n j p : ℕ} (hj : j < n) (hp : 1 < p)
    (dv : p ∣ total n j) (small : p*p ≤ total n j)
    (reach : 5*(n-(j+1)) ≤ total n j) (hi : total n j < 5*(n-(j+1))+5) :
    ∃ q : ℕ, 1 < q ∧ q % 2 = 1 ∧ q ∣ total n j + 1 ∧ q ≤ 5*(p-(n-(j+1))%p) := by
  obtain ⟨d,h,hd,le,big,odd,fac,_,rel⟩ := predecessor hj hp dv small reach
  by_cases zero : 5*(n-(j+1)+d) = total n j + 1
  · exact ⟨5,by decide,by decide,by rw [← zero];exact dvd_mul_right _ _,by omega⟩
  have b := Nat.le_of_dvd (by omega : 0 < 5*(n-(j+1)+d)-(total n j+1)) rel
  exact ⟨h,big,odd,fac,by omega⟩

theorem exclude {n j : ℕ} (hj : j < n) (r : ℕ) (hr : n-(j+1) = r)
    (base : 5 ≤ r) (cls : r%5 = 4) : total n j ≠ 5*r := by
  intro eq
  obtain ⟨d,h,hd,le,big,odd,_,_,rel⟩ := predecessor (p:=5) hj (by decide)
    (by rw [eq];exact dvd_mul_right _ _) (by omega) (by omega)
  rw [hr] at le rel
  have b := Nat.le_of_dvd (by omega : 0 < 5*(r+d)-(total n j+1)) rel
  have h3 : h=3 := by omega
  rw [h3] at rel
  omega
#print axioms predecessor
#print axioms neighbor
#print axioms exclude
end OMA.S_oeis_a375345
