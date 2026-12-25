import Double
namespace Gap

lemma noDigit {P B k t : ℕ} (P0 : 29≤P) (pr : P%3=1)
    (b : B ≡ 1 [MOD P]) (lt : t<2*P) (td : 3 ∣ t) (h : t*B ≡ k*P+4 [MOD 2*P]) : False := by
  have hp := h.of_dvd (dvd_mul_left P 2)
  have hv : k*P ≡ 0 [MOD P] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left P k)
  have a := ((b.mul_left t).symm.trans hp).trans (hv.add_right 4)
  simp only [mul_one,zero_add] at a
  have eq : t%P=4 := Eq.trans a (Nat.mod_eq_of_lt (by omega))
  by_cases sm : t<P
  · rw [Nat.mod_eq_of_lt sm] at eq
    omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at eq
    omega

lemma minusOne {P q B d : ℕ} (po : P%2=1) (qm : P ∣ q+1)
    (be : 2*B+q^(2*d+1)=q*q^(2*d+1)) : B ≡ 1 [MOD P] := by
  have z : q+1 ≡ 0 [MOD P] := Nat.modEq_zero_iff_dvd.mpr qm
  have y := z.mul_left q
  rw [mul_add,mul_one,mul_zero] at y
  have sq : q*q ≡ 1 [MOD P] := by
    apply Nat.ModEq.add_right_cancel' q
    rw [add_comm 1]
    exact y.trans z.symm
  rw [← pow_two] at sq
  have a : q^(2*d+1) ≡ q [MOD P] := by
    rw [pow_succ,pow_mul]
    simpa using (sq.pow d).mul_right q
  have v := (a.mul_left q).trans (show q*q ≡ 1 [MOD P] by rwa [← pow_two])
  rw [← be] at v
  have g : 2*B ≡ 2*1 [MOD P] := by
    apply Nat.ModEq.add_right_cancel a
    have r : 2*1+q ≡ 1 [MOD P] := by
      rw [show 2*1+q=q+1+1 by omega]
      simpa using z.add_right 1
    exact v.trans r.symm
  exact g.cancel_left_of_coprime (by rw [Nat.gcd_comm,Nat.gcd_rec,po];simp)

lemma unique {A B P k t u : ℕ} (c : B.Coprime A) (d : 2*P ∣ A)
    (lt : t<2*P) (lu : u<2*P)
    (ht : t*B ≡ k*P+4 [MOD 2*P]) (hu : u*B ≡ k*P+4 [MOD 2*P]) : t=u := by
  have h := (ht.trans hu.symm).cancel_right_of_coprime (c.symm.of_dvd_left d)
  exact (Nat.mod_eq_of_lt lt).symm.trans (Eq.trans h (Nat.mod_eq_of_lt lu))

theorem earlierRepeated {p P q d B J k : ℕ} (p0 : 29≤p) (P0 : 29≤P) (pq : p<q)
    (be : 2*B+(q^(2*d+1))=q*(q^(2*d+1))) (endpt : J+4=2*(p*P)*(q*(q^(2*d+1)))) (hk : p+1=2*k)
    (cop : B.Coprime ((p+1)*P)) (res : J%3=1) (lres : (((p+1)*P)*(2*B))%3=1)
    (co : (p*P).Coprime (q*(q^(2*d+1)))) (odd : Nat.Coprime 2 ((p*P)*(q*(q^(2*d+1)))))
    (half : W (p*P) ^ ((p+1)*P) = -1) (per : W (q*(q^(2*d+1))) ^ (2*B) = 1)
    (hit : 2*((p*P)*(q*(q^(2*d+1)))) ∣ Nat.fib J + 5)
    (po : P%2=1) (pr : P%3=1) (qm : P ∣ q+1) :
    ∃ j, 0<j ∧ j<J ∧ 2*((p*P)*(q*q^(2*d+1))) ∣ Nat.fib j+5 := by
  by_contra! no
  obtain ⟨t,lt,td,h,_⟩ := digit p0 P0 pq (pow_pos (show 0<q by omega) _) be endpt hk cop res lres co odd half per hit no
  exact noDigit P0 pr (minusOne po qm be) lt td h

#print axioms earlierRepeated
#print axioms unique
end Gap
