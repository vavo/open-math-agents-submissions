import First
namespace Gap

lemma short {p P q D B J : ℕ} (p0 : 29≤p) (P0 : 29≤P) (pq : p<q) (D0 : 0<D)
    (be : 2*B+D=q*D) (endpt : J+4=2*(p*P)*(q*D)) :
    ((p+1)*P)*(2*B)<J ∧ 2*(((p+1)*P)*(2*B))<J+2*P*(2*B) := by
  have big : 30*D ≤ q*D := Nat.mul_le_mul_right D (by omega)
  have s : (p+1)*(2*B)+4 < 2*p*(q*D) := by nlinarith
  have u : 2*((p+1)*(2*B))+4 < 2*p*(q*D)+2*(2*B) := by nlinarith
  constructor
  · nlinarith only [endpt,P0,Nat.mul_lt_mul_of_pos_right s (show P>0 by omega)]
  · nlinarith only [endpt,P0,Nat.mul_lt_mul_of_pos_right u (show P>0 by omega)]

lemma residue {p P q D B J k t : ℕ} (hk : p+1=2*k) (endpt : J+4=2*(p*P)*(q*D))
    (h : 2*J+t*(2*B) ≡ (p+1)*P [MOD 2*((p+1)*P)]) :
    t*B ≡ k*P+4 [MOD 2*P] := by
  rw [hk] at h
  have h' := h.of_dvd (show 2*(2*P) ∣ 2*(2*k*P) from ⟨k,by ring⟩)
  have he : 2*(J+4) ≡ 0 [MOD 2*(2*P)] := Nat.modEq_zero_iff_dvd.mpr
    ⟨p*(q*D),by rw [endpt];ring⟩
  have s := h'.add_right 8
  rw [show 2*J+t*(2*B)+8=2*(J+4)+2*(t*B) by ring,
    show 2*k*P+8=0+2*(k*P+4) by ring] at s
  exact Nat.ModEq.mul_left_cancel' (by decide : 2≠0) (Nat.ModEq.add_left_cancel he s)

theorem digit {p P q D B J k : ℕ} (p0 : 29≤p) (P0 : 29≤P) (pq : p<q) (D0 : 0<D)
    (be : 2*B+D=q*D) (endpt : J+4=2*(p*P)*(q*D)) (hk : p+1=2*k)
    (cop : B.Coprime ((p+1)*P)) (res : J%3=1) (lres : (((p+1)*P)*(2*B))%3=1)
    (co : (p*P).Coprime (q*D)) (odd : Nat.Coprime 2 ((p*P)*(q*D)))
    (half : W (p*P) ^ ((p+1)*P) = -1) (per : W (q*D) ^ (2*B) = 1)
    (hit : 2*((p*P)*(q*D)) ∣ Nat.fib J + 5)
    (no : ∀ j, 0<j → j<J → ¬ 2*((p*P)*(q*D)) ∣ Nat.fib j+5) :
    ∃ t < 2*P, 3 ∣ t ∧ t*B ≡ k*P+4 [MOD 2*P] ∧
      J + t*(2*B) ≤ 2*(((p+1)*P)*(2*B)) ∧ 2*J+t*(2*B) ≡ (p+1)*P [MOD 2*((p+1)*P)] := by
  have ev : Even J := by
    rw [even_iff_two_dvd]
    rw [mul_assoc 2] at endpt
    omega
  have a : Even ((p+1)*P) := ⟨k*P,by rw [hk];ring⟩
  obtain ⟨lo,hi⟩ := short p0 P0 pq D0 be endpt
  have b : 0<B := by nlinarith
  obtain ⟨t,_,td,sz,h⟩ := gap (by positivity) b a cop lo res lres (onlyThree ev co odd half per hit no)
  refine ⟨t,?_,td,residue hk endpt h,sz,h⟩
  by_contra! lg
  have := Nat.mul_le_mul_right (2*B) lg
  omega

#print axioms digit
end Gap
