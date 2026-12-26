import Run
open OMA.S_oeis_a394514 A394514F
namespace Departure

def slope (d q i : ℕ) :=
  term (i+1) = d*q ∧ q ∣ term i ∧ q ∣ term (i+2) ∧
    ((term i < term (i+1) ∧ term (i+1) < term (i+2)) ∨
     (term (i+2) < term (i+1) ∧ term (i+1) < term i))

lemma far {q x y : ℕ} (a : q ∣ x) (b : q ∣ y) (h : x < y) : x+q ≤ y := by
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub b a)
  omega

lemma splitSlope {d q i v : ℕ} (hd : 1 < d) (s : slope d q i)
    (hn : 0 < v) (hv : d ∣ v) (free : v ∉ terms (i+1)) :
    v+q ≤ d*q ∨ d*q+q ≤ v := by
  obtain ⟨e,dx,dz,t⟩ := s
  have hy : d ∣ term (i+1) := e.symm ▸ dvd_mul_right d q
  have mid : q ∣ term (i+1) := e.symm ▸ dvd_mul_left q d
  have rel := link hd hv hy hn
  rcases t with ⟨a,b⟩|⟨a,b⟩
  · have f := far mid dz b
    have g : term (i+2) ≤ v := by
      by_contra! h
      exact free (clear (tripleAt i) (by omega) hn h rel (present i))
    omega
  · have f := far dz mid a
    have g := far mid dx b
    by_cases H : v < term i
    · have := descend (tripleAt i) hn H free rel
      omega
    omega

theorem spaced {d q r i j : ℕ} (hd : 1 < d)
    (s : slope d q i) (t : slope d r j) (lt : q < r) :
    (d+1)*q ≤ d*r := by
  have dq : 0 < d*q := by rw [←s.1];exact lt_of_lt_of_le (by decide : 0 < 2) (inv (i+1)).2.2.1
  have dr : d*q < d*r := Nat.mul_lt_mul_of_pos_left lt (by omega)
  have free {i j q : ℕ} (e : term (j+1) = d*q) (h : i < j) : d*q ∉ terms (i+1) := by
    rw [←e];exact fresh (by omega)
  rw [Nat.add_mul,one_mul]
  rcases lt_trichotomy i j with a|a|a
  · have := splitSlope hd s (by omega : 0 < d*r) (dvd_mul_right d r) (free t.1 a)
    omega
  · subst j;have := s.1;have := t.1;omega
  · have := splitSlope hd t dq (dvd_mul_right d q) (free s.1 a)
    omega
end Departure
#print axioms Departure.spaced
