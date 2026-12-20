import OMAReductions.R_oeis_a393710_R2
-- Finiteness proof from @wzwzwz9394, receipt 89549. Finite sweep omitted for this step.

/-!
OEIS A393710. Counting positive triples x<y<z with x²+yz=n.

Sources for the argument
* The Left to Solve notes of thehalvo (#652882, #653587, #654928 to #656359)
  and connoranderson (#1328696, #1329117, #1331744) on the near-square
  screen, small-root constructions, square-factor scaling and exceptional cases.
* The determinant method of Green with the finite-field test of van Dijk
  and refinements of twinheterodox and mira_cairn, as presented in
  mira_cairn, rStation tenth_discriminant paper 1 v3, Appendix C.1,
  https://rstation.ai/problems/tenth_discriminant/papers/1 .
  The weighted comparison in C.2 and C.3 also motivated the argument here.

The proof uses an explicit encoding of large square roots by small ones,
a finite Euler product with weighted estimates, and a determinant over a
quadratic algebra. There is no analytic exceptional discriminant.
-/


namespace TripleRoot
open OMA.S_oeis_a393710

abbrev Triple := ℕ × ℕ × ℕ

def sol (n : ℕ) : Finset Triple :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.1 ^ 2 + t.2.1 * t.2.2 = n))

theorem mem {n x y z : ℕ} :
    (x,y,z) ∈ sol n ↔ 0<x ∧ x<y ∧ y<z ∧ x^2+y*z=n := by
  simp only [sol, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hx,_⟩,_⟩,hy,hz,he⟩
    exact ⟨hx,hy,hz,he⟩
  rintro ⟨hx,hy,hz,rfl⟩
  have hs : z ≤ y*z := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem block {n x y : ℕ} (hx : 0<x) (hy : x<y) (h : x^2 ≡ n [MOD y])
    (hl : x^2+y^2 < n) : ∃ z : ℕ, (x,y,z) ∈ sol n := by
  obtain ⟨z,hz⟩ := (Nat.modEq_iff_dvd' (by omega : x^2≤n)).mp h
  have hz' : y < z := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ y by omega)
    rw [← sq]
    omega
  exact ⟨z,mem.mpr ⟨hx,hy,hz',by omega⟩⟩

theorem pair {n x y z u v w : ℕ}
    (h : (x,y,z) ∈ sol n) (h' : (u,v,w) ∈ sol n)
    (hne : x≠u ∨ y≠v) : 2 ≤ a n := by
  have hn : (x,y,z) ≠ (u,v,w) := by simp;tauto
  calc
    2 = ({(x,y,z),(u,v,w)} : Finset Triple).card := by simp [hn]
    _ ≤ (sol n).card := Finset.card_le_card (by intro t ht; simp only [Finset.mem_insert,Finset.mem_singleton] at ht;rcases ht with rfl|rfl; exact h; exact h')
    _ = a n := rfl

theorem opposite {n y r : ℕ} (ho : y%2=1) (hr : ¬y ∣ r)
    (hs : r^2 ≡ n [MOD y]) (hl : 2*y^2≤n) : 2 ≤ a n := by
  have hy : 0<y := by omega
  let x := r%y
  have hx : 0<x := Nat.pos_of_ne_zero (fun h ↦ hr (Nat.dvd_of_mod_eq_zero h))
  have hx' : x<y := Nat.mod_lt _ hy
  have hh := ((Nat.mod_modEq r y).pow 2).trans hs
  change x^2 ≡ n [MOD y] at hh
  have hu : (y-x)^2 ≡ n [MOD y] := by
    refine Nat.ModEq.trans ?_ hh
    rw [Nat.modEq_iff_dvd, Nat.cast_pow,Nat.cast_pow,Nat.cast_sub hx'.le]
    exact ⟨2*(x:ℤ)-y,by ring⟩
  obtain ⟨z,hz⟩ := block hx hx' hh (by nlinarith)
  obtain ⟨w,hw⟩ := block (by omega : 0<y-x) (by omega) hu
    (by nlinarith [Nat.sub_add_cancel hx'.le])
  exact pair hz hw (Or.inl (by omega))

theorem scale {n b : ℕ} (hb : 0<b) : a n ≤ a (n*b^2) := by
  let f : Triple → Triple := fun t ↦ (t.1*b,t.2.1*b,t.2.2*b)
  change (sol n).card ≤ (sol (n*b^2)).card
  apply Finset.card_le_card_of_injOn f
  · rintro ⟨x,y,z⟩ h
    obtain ⟨hx,hy,hz,rfl⟩ := mem.mp h
    exact mem.mpr ⟨Nat.mul_pos hx hb,Nat.mul_lt_mul_of_pos_right hy hb,
      Nat.mul_lt_mul_of_pos_right hz hb,by dsimp [f];ring⟩
  · rintro ⟨x,y,z⟩ _ ⟨u,v,w⟩ _ h
    simp only [f,Prod.mk.injEq] at h ⊢
    exact ⟨Nat.eq_of_mul_eq_mul_right hb h.1,
      Nat.eq_of_mul_eq_mul_right hb h.2.1,Nat.eq_of_mul_eq_mul_right hb h.2.2⟩

theorem split_off (n : ℕ) (hn : 0<n) : ∃ d b : ℕ, Squarefree d ∧ 0<d ∧ 0<b ∧ n=d*b^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hf : Squarefree n
    · exact ⟨n,1,hf,hn,by decide,by simp⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hf
    push Not at hf
    obtain ⟨p,hp,m,rfl⟩ := hf
    have hm : 0 < m := Nat.pos_of_mul_pos_left hn
    have hl : m < p*p*m := by
      have ht := hp.two_le
      exact lt_mul_of_one_lt_left hm (by nlinarith)
    obtain ⟨d,b,hd,hd',hb,rfl⟩ := ih _ hl hm
    exact ⟨d,p*b,hd,hd',Nat.mul_pos hp.pos hb,by ring⟩

end TripleRoot

namespace TripleRoot
open OMA.S_oeis_a393710

def step (d i : ℕ) := 4*d*(i+1)^2-1

theorem step_spec {d : ℕ} (hd : 0<d) (i : ℕ) :
    3 ≤ step d i ∧ step d i%4=3 ∧
    (2*d*(i+1))^2 ≡ d [MOD step d i] ∧
    (2*d*(i+1))*(2*(i+1)) ≡ 1 [MOD step d i] := by
  have hh : 1 ≤ d*(i+1)^2 := by exact Nat.mul_pos hd (by positivity)
  have he : step d i + 1 = 4*d*(i+1)^2 := by
    unfold step
    rw [Nat.sub_add_cancel (by nlinarith)]
  have hm : 4*d*(i+1)^2 ≡ 1 [MOD step d i] := by
    rw [← he,Nat.ModEq,Nat.add_mod]
    simp
  have hl : step d i+1 = 4*(d*(i+1)^2) := by rw [he];ring
  refine ⟨by omega,by omega,?_,?_⟩
  · convert hm.mul_right d using 1 <;> ring
  · convert hm using 1; ring

theorem witness {n d b y r u : ℕ} (hy : 2≤y) (hn : n=d*b^2)
    (hl : 2*y^4<n) (hr : r^2 ≡ d [MOD y]) (hu : r*u ≡ 1 [MOD y]) :
    ∃ t ∈ sol n, t.2.1=y ∨ t.2.1=y^2 := by
  by_cases h : y ∣ b
  · have hd : y^2 ∣ n := by rw [hn]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h _) _
    have ht : y^2 ≡ n [MOD y^2] :=
      (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).trans (Nat.modEq_zero_iff_dvd.mpr hd).symm
    obtain ⟨z,hz⟩ := block (by omega : 0<y) (show y<y^2 by nlinarith) ht
      (by nlinarith [Nat.pow_le_pow_right (by omega : 0<y) (by decide : 2≤4)])
    exact ⟨(y,y^2,z),hz,Or.inr rfl⟩
  have hh : 0 < (r*b)%y := by
    apply Nat.pos_of_ne_zero
    intro he
    have he' : r*b ≡ 0 [MOD y] := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero he)
    have hq := (hu.mul_right b).symm.trans (show r*u*b ≡ 0 [MOD y] by
      rw [mul_right_comm]
      simpa using he'.mul_right u)
    apply h
    exact Nat.modEq_zero_iff_dvd.mp (by simpa using hq)
  have ht : ((r*b)%y)^2 ≡ n [MOD y] := by
    refine ((Nat.mod_modEq _ _).pow 2).trans ?_
    rw [mul_pow,hn]
    exact hr.mul_right _
  have hx := Nat.mod_lt (r*b) (by omega : 0<y)
  obtain ⟨z,hz⟩ := block hh hx ht
    (by nlinarith [Nat.pow_le_pow_right (by omega : 0<y) (by decide : 2≤4)])
  exact ⟨((r*b)%y,y,z),hz,Or.inl rfl⟩

theorem same_step {v y z : ℕ} (hy : y%4=3) (hz : z%4=3)
    (hh : v=y ∨ v=y^2) (hh' : v=z ∨ v=z^2) : y=z := by
  have h₁ : y^2 % 4 = 1 := by rw [Nat.pow_mod,hy]
  have h₂ : z^2 % 4 = 1 := by rw [Nat.pow_mod,hz]
  rcases hh with hh|hh <;> rcases hh' with hh'|hh'
  · omega
  · omega
  · omega
  · exact (Nat.pow_left_inj (by decide : 2≠0)).mp (by omega)

theorem fixed {d b n M T : ℕ} (hd : 0<d) (hd' : d≤M) (hn : n=d*b^2)
    (hl : 2*(4*M*T^2)^4<n) : T ≤ a n := by
  have hh : ∀ i ∈ Finset.range T, ∃ t ∈ sol n,
      t.2.1 = step d i ∨ t.2.1 = step d i ^ 2 := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    obtain ⟨hy,_,hr,hu⟩ := step_spec hd i
    apply witness (by omega : 2 ≤ step d i) hn _ hr hu
    have hs : step d i ≤ 4*M*T^2 := by
      apply (Nat.sub_le _ _).trans
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hi' 2)
    exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hs _)).trans_lt hl
  choose! f hf hs using hh
  change T ≤ (sol n).card
  rw [← Finset.card_range T]
  apply Finset.card_le_card_of_injOn f hf
  intro i hi j hj he
  have hj' := hs j hj
  rw [← he] at hj'
  have hq := same_step (step_spec hd i).2.1 (step_spec hd j).2.1 (hs i hi) hj'
  have hi' := (step_spec hd i).1
  have hj'' := (step_spec hd j).1
  unfold step at hq hi' hj''
  have h₁ : 4*d*(i+1)^2 = 4*d*(j+1)^2 := by omega
  have h₂ := Nat.eq_of_mul_eq_mul_left (show 0<4*d by omega) h₁
  exact Nat.succ.inj ((Nat.pow_left_inj (by decide : 2≠0)).mp h₂)

theorem growth (h : ∀ T : ℕ, ∃ M : ℕ, ∀ d : ℕ, M<d → Squarefree d → T<a d) :
    ∀ T : ℕ, {n : ℕ | a n = T}.Finite := by
  intro T
  obtain ⟨M,hM⟩ := h T
  apply (Set.finite_Iic (2*(4*M*(T+1)^2)^4)).subset
  intro n hn
  change a n=T at hn
  change n ≤ _
  by_contra! hbig
  obtain ⟨d,b,hs,hd,hb,he⟩ := split_off n (by omega)
  rcases le_or_gt d M with hl|hl
  · have := fixed hd hl he hbig
    omega
  have hh := (hM d hl hs).trans_le (scale hb)
  rw [← he] at hh
  omega

end TripleRoot

namespace TripleRoot

theorem approximation {m r : ℤ} {B : ℝ} (hb : 0<B) (hm : B<(m:ℝ)) :
    ∃ k j : ℤ, 0<k ∧ IsCoprime j k ∧
      (k:ℝ) ≤ Real.sqrt ((m:ℝ)/B) ∧
      ((k:ℝ)*r-j*m)^2 ≤ (m:ℝ)*B := by
  let Q := Real.sqrt ((m:ℝ)/B)
  have hm' : 0<(m:ℝ) := hb.trans hm
  have hs : Q^2=(m:ℝ)/B := Real.sq_sqrt (by positivity)
  have hq : 1≤Q := Real.one_le_sqrt.mpr (by rw [le_div_iff₀ hb,one_mul]; exact hm.le)
  have hf : 0 < ⌊Q⌋₊ := Nat.floor_pos.mpr hq
  obtain ⟨q,hq',hd⟩ := Real.exists_rat_abs_sub_le_and_den_le ((r:ℝ)/m) hf
  have hden : 0<(q.den:ℝ) := by exact_mod_cast q.pos
  refine ⟨q.den,q.num,by exact_mod_cast q.pos,
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using q.reduced),?_,?_⟩
  · push_cast
    exact (show (q.den:ℝ) ≤ (⌊Q⌋₊:ℝ) by exact_mod_cast hd).trans (Nat.floor_le (by linarith))
  push_cast
  let d := (⌊Q⌋₊:ℝ)+1
  have hdp : 0<d := by unfold d;positivity
  have ha : |(q.den:ℝ)*r-q.num*m| ≤ (m:ℝ)/d := by
    rw [Rat.cast_def] at hq'
    calc
      _ = |(r:ℝ)/m-(q.num:ℝ)/q.den| * ((m:ℝ)*q.den) := by
        rw [← abs_of_pos (mul_pos hm' hden),← abs_mul]
        congr 1
        field_simp
      _ ≤ (1 / (d*q.den)) * ((m:ℝ)*q.den) :=
        mul_le_mul_of_nonneg_right hq' (by positivity)
      _ = _ := by field_simp
  have hq0 : 0<Q := by linarith
  have hh := ha.trans (div_le_div_of_nonneg_left hm'.le hq0 (Nat.lt_floor_add_one Q).le)
  calc
    _ = |(q.den:ℝ)*r-q.num*m|^2 := (sq_abs _).symm
    _ ≤ ((m:ℝ)/Q)^2 := pow_le_pow_left₀ (abs_nonneg _) hh 2
    _ = _ := by rw [div_pow,hs];field_simp

structure Record (n m r a v k u : ℤ) : Prop where
  modpos : 0 < m
  repr : 0≤r ∧ r < m
  pos : 0<a
  root : 0≤v ∧ v<a ∧ a ∣ v^2-n
  cong : a ∣ k*v+u
  size : |u^2-n*k^2| = a*m
  data : ∃ c h l : ℤ, c≠0 ∧ u^2-n*k^2=c*m ∧
    c*h=u*v+n*k ∧ c*l=k*v+u ∧ u*l-k*h=m ∧ m ∣ u-k*r ∧ m ∣ h-l*r

theorem restore {n m r a v k u M R : ℤ}
    (h : Record n m r a v k u) (g : Record n M R a v k u) :
    m=M ∧ r=R := by
  have hm := mul_left_cancel₀ h.pos.ne' (h.size.symm.trans g.size)
  subst M
  have hp := h.modpos
  obtain ⟨c,h₁,l,hc,he,hh,hl,hd,hu,hv⟩ := h.data
  obtain ⟨d,h₂,L,_,he',hh',hl',_,hu',hv'⟩ := g.data
  have hcd := mul_right_cancel₀ hp.ne' (he.symm.trans he')
  subst d
  have hlL := mul_left_cancel₀ hc (hl.trans hl'.symm)
  subst L
  have hhe := mul_left_cancel₀ hc (hh.trans hh'.symm)
  subst h₂
  obtain ⟨t,ht⟩ := hu
  obtain ⟨s,hs⟩ := hv
  have hb : t*l-k*s=1 := by
    apply mul_left_cancel₀ hp.ne'
    linear_combination -l*ht+k*hs+hd
  have he₁ := dvd_sub (show m ∣ u-k*r from ⟨t,ht⟩) hu'
  have he₂ := dvd_sub (show m ∣ h₁-l*r from ⟨s,hs⟩) hv'
  have he₃ := dvd_sub (dvd_mul_of_dvd_right he₂ t) (dvd_mul_of_dvd_right he₁ s)
  rw [show t*(h₁-l*r-(h₁-l*R))-s*(u-k*r-(u-k*R))=R-r by
    linear_combination (R-r)*hb] at he₃
  have rr := h.repr
  have rs := g.repr
  have heq := Int.ModEq.symm (Int.modEq_iff_dvd.mpr he₃)
  unfold Int.ModEq at heq
  rw [Int.emod_eq_of_lt rs.1 rs.2,Int.emod_eq_of_lt rr.1 rr.2] at heq
  exact ⟨rfl,heq.symm⟩
end TripleRoot

namespace TripleRoot

theorem reduce_lattice {n m r j k u : ℤ} (hm : 0 < m) (hr : 0≤r ∧ r < m)
    (hr' : m ∣ r^2-n) (hp : IsCoprime j k) (hu : u=k*r-j*m)
    (hne : u^2≠n*k^2) :
    ∃ a v : ℤ, Record n m r a v k u := by
  obtain ⟨f,hf⟩ := hr'
  obtain ⟨P,Q,hpq⟩ := hp
  let c := k^2*f-2*k*r*j+j^2*m
  have hc : u^2-n*k^2=c*m := by
    rw [hu]
    unfold c
    linear_combination k^2*hf
  have hcn : c≠0 := by
    intro hz
    rw [hz,zero_mul] at hc
    exact hne (sub_eq_zero.mp hc)
  let a := |c|
  have ha : 0<a := abs_pos.mpr hcn
  let l₀ := -P
  let h₀ := l₀*r-Q*m
  let v₀ := k*l₀*f+(-k*Q-j*l₀)*r+j*Q*m
  have hd₀ : u*l₀-k*h₀=m := by
    rw [hu]
    unfold h₀ l₀
    linear_combination m*hpq
  have hv₀ : u*h₀-n*k*l₀=v₀*m := by
    rw [hu]
    unfold h₀ v₀
    linear_combination k*l₀*hf
  let v := v₀%a
  obtain ⟨t,ht⟩ : c ∣ v₀-v := by
    have hs : c ∣ a := by simp [a]
    exact dvd_trans hs ⟨v₀/a,by unfold v; linarith [Int.emod_add_mul_ediv v₀ a]⟩
  let h := h₀-t*u
  let l := l₀-t*k
  have hl : h=l*r+(-Q+t*j)*m := by
    unfold h l h₀
    rw [hu]
    ring
  have hv : u*h-n*k*l=v*m := by
    unfold h l
    linear_combination hv₀-t*hc+m*ht
  have hd : u*l-k*h=m := by
    unfold h l
    linear_combination hd₀
  have hv' : h^2-n*l^2=(l^2*f+2*l*r*(-Q+t*j)+(-Q+t*j)^2*m)*m := by
    rw [hl]
    linear_combination l^2*hf
  have he : v^2-n=c*(l^2*f+2*l*r*(-Q+t*j)+(-Q+t*j)^2*m) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hm.ne')
    calc
      _ = (v*m)^2-n*m^2 := by ring
      _ = (u^2-n*k^2)*(h^2-n*l^2) := by
        rw [← hv,← hd]
        ring
      _ = _ := by rw [hc,hv']; ring
  have hs : a ∣ c := by simp [a]
  have h₁ : c*h=u*v+n*k := by
    apply mul_right_cancel₀ hm.ne'
    linear_combination -h*hc+u*hv+n*k*hd
  have h₂ : c*l=k*v+u := by
    apply mul_right_cancel₀ hm.ne'
    linear_combination -l*hc+k*hv+u*hd
  refine ⟨a,v,hm,hr,ha,⟨Int.emod_nonneg _ ha.ne',Int.emod_lt_of_pos _ ha,?_⟩,
    ?_,?_,c,h,l,hcn,hc,h₁,h₂,hd,?_,?_⟩
  · rw [he]
    exact dvd_mul_of_dvd_left hs _
  · rw [← h₂]
    exact dvd_mul_of_dvd_left hs _
  · rw [hc, abs_mul, abs_of_pos hm]
  · exact ⟨-j,by rw [hu];ring⟩
  · exact ⟨-Q+t*j,by rw [hl];ring⟩

theorem encode {n m r : ℤ} {B : ℝ} (hb : 0<B) (hb' : B^2=n)
    (hs : ∀ u k : ℤ, 0<k → u^2≠n*k^2) (hm : B<(m:ℝ)) (hr : 0≤r ∧ r < m)
    (hr' : m ∣ r^2-n) :
    ∃ a v k u : ℤ, Record n m r a v k u ∧ (a:ℝ) ≤ B ∧ 0<k ∧
      (k:ℝ) ≤ Real.sqrt ((m:ℝ)/B) := by
  obtain ⟨k,j,hk,hkj,hk',h₁⟩ := approximation (r:=r) hb hm
  let u := k*r-j*m
  have hm' : 0 < (m:ℝ) := hb.trans hm
  obtain ⟨a,v,ht⟩ := reduce_lattice (by exact_mod_cast hm') hr hr' hkj rfl (hs u k hk)
  refine ⟨a,v,k,u,ht,?_,hk,hk'⟩
  have hu : (u:ℝ)^2 ≤ (m:ℝ)*B := by
    unfold u;push_cast;exact h₁
  have h₂ : (n:ℝ)*(k:ℝ)^2 ≤ (m:ℝ)*B := by
    have hv := pow_le_pow_left₀ (by positivity : 0≤(k:ℝ)) hk' 2
    rw [Real.sq_sqrt (by positivity)] at hv
    rw [← hb']
    calc
      _ ≤ B^2*((m:ℝ)/B) := mul_le_mul_of_nonneg_left hv (sq_nonneg _)
      _ = _ := by field_simp
  have h₃ : 0 ≤ (n:ℝ)*(k:ℝ)^2 := by rw [← hb'];positivity
  have h₄ : |(u:ℝ)^2-(n:ℝ)*(k:ℝ)^2| = (a:ℝ)*m := by exact_mod_cast ht.size
  apply le_of_mul_le_mul_right _ hm'
  rw [← h₄,abs_le]
  constructor <;> nlinarith
end TripleRoot

namespace TripleRoot

theorem segment {a c : ℤ} (ha : 0<a) {L U : ℝ} (hLU : L≤U)
    (S : Finset ℤ) (hS : ∀ z ∈ S, L≤(z:ℝ) ∧ (z:ℝ)≤U ∧ a ∣ z+c) :
    (S.card:ℝ) ≤ 1+(U-L)/a := by
  have ha' : 0<(a:ℝ) := by exact_mod_cast ha
  have hu : 0≤(U-L)/a := div_nonneg (by linarith) ha'.le
  rcases S.eq_empty_or_nonempty with rfl|hn
  · simp;linarith
  let b := S.min' hn
  let f := fun z : ℤ ↦ (z-b)/a
  have hb := hS b (S.min'_mem hn)
  have hf : ∀ z ∈ S, f z * a = z-b := by
    intro z hz
    apply Int.ediv_mul_cancel
    simpa using dvd_sub (hS z hz).2.2 hb.2.2
  have hi : Set.InjOn f ↑S := by
    intro x hx y hy he
    have he' := hf x hx
    rw [he,hf y hy] at he'
    omega
  have hz : ∀ z ∈ S, f z ∈ Finset.Icc 0 ⌊(U-L)/a⌋ := by
    intro z hz
    have ht := hf z hz
    refine Finset.mem_Icc.mpr ⟨?_,Int.le_floor.mpr ((le_div_iff₀ ha').mpr ?_)⟩
    · apply le_of_mul_le_mul_right _ ha
      rw [zero_mul,ht]
      exact sub_nonneg.mpr (S.min'_le z hz)
    rw [← Int.cast_mul,ht,Int.cast_sub]
    linarith [hb.1,(hS z hz).2.1]
  have hl := Finset.card_le_card_of_injOn f hz hi
  rw [Int.card_Icc,sub_zero] at hl
  have hr : 0≤⌊(U-L)/a⌋ := Int.floor_nonneg.mpr hu
  have ht : (S.card:ℤ) ≤ ⌊(U-L)/a⌋+1 := by omega
  have hw := (show ((S.card:ℤ):ℝ) ≤ ((⌊(U-L)/a⌋+1:ℤ):ℝ) by exact_mod_cast ht)
  push_cast at hw
  linarith [Int.floor_le ((U-L)/a)]

theorem abs_segment {a c : ℤ} (ha : 0<a) {L U : ℝ} (hLU : L≤U)
    (S : Finset ℤ) (hS : ∀ z ∈ S, L≤|(z:ℝ)| ∧ |(z:ℝ)|≤U ∧ a ∣ z+c) :
    (S.card:ℝ) ≤ 2+2*(U-L)/a := by
  have hp := segment (c:=c) ha hLU (S.filter (0≤·)) (by
    intro z hz
    obtain ⟨hz,he⟩ := Finset.mem_filter.mp hz
    have h := hS z hz
    rwa [abs_of_nonneg (by exact_mod_cast he : 0≤(z:ℝ))] at h)
  have hn := segment (c:=c) ha (neg_le_neg hLU) (S.filter (¬0≤·)) (by
    intro z hz
    obtain ⟨hz,he⟩ := Finset.mem_filter.mp hz
    have h := hS z hz
    rw [abs_of_nonpos (by exact_mod_cast (le_of_not_ge he) : (z:ℝ)≤0)] at h
    exact ⟨by linarith [h.2.1],by linarith [h.1],h.2.2⟩)
  have hh := Finset.card_filter_add_card_filter_not (s:=S) (0≤·)
  rw [← hh,Nat.cast_add]
  apply (add_le_add hp hn).trans
  exact le_of_eq (by ring)

theorem band {a c : ℤ} (ha : 0<a) {B X q : ℝ} (hB : 0<B) (hX : 0<X)
    (hq : 0<q) (S : Finset ℤ)
    (hS : ∀ z ∈ S, |(z:ℝ)^2-(B*q)^2|≤(a:ℝ)*X ∧ a ∣ z+c) :
    (S.card:ℝ) ≤ 2 + (if q ≤ Real.sqrt ((a:ℝ)*X)/B then
      3*Real.sqrt ((a:ℝ)*X)/a else (3*X/B)/q) := by
  have hp : 0<(a:ℝ) := by exact_mod_cast ha
  split
  next he =>
    have he' := (le_div_iff₀ hB).mp he
    have hd := Real.sq_sqrt (mul_pos hp hX).le
    have hu := pow_le_pow_left₀ (mul_pos hq hB).le he' 2
    have hhh : 0 ≤ 3*Real.sqrt ((a:ℝ)*X)/2 := by positivity
    apply (abs_segment (c:=c) ha hhh S (by
      intro z hz
      have h := abs_le.mp (hS z hz).1
      refine ⟨abs_nonneg _,?_,(hS z hz).2⟩
      apply le_of_sq_le_sq _ hhh
      rw [sq_abs]
      nlinarith only [hu,h.2,hd,mul_pos hp hX])).trans
    exact le_of_eq (by ring)
  next _ =>
    let t := B*q
    have ht : 0<t := mul_pos hB hq
    let A := (a:ℝ)*X
    have hA : 0<A := mul_pos hp hX
    have hl : t-A/t ≤ t+A/(2*t) := by
      linarith [div_pos hA ht,div_pos hA (show 0<2*t by positivity)]
    apply (abs_segment (c:=c) ha hl S (by
      intro z hz
      have h : -A≤(z:ℝ)^2-t^2 ∧ (z:ℝ)^2-t^2≤A := abs_le.mp (hS z hz).1
      refine ⟨?_,?_,(hS z hz).2⟩
      · rw [sub_le_comm, le_div_iff₀ ht]
        rcases le_total |(z:ℝ)| t with hle|hle
        · nlinarith only [mul_le_mul_of_nonneg_left hle (abs_nonneg (z:ℝ)),sq_abs (z:ℝ),h.1]
        · nlinarith [mul_le_mul_of_nonneg_right hle ht.le]
      · rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
        nlinarith only [sq_nonneg (|(z:ℝ)|-t),sq_abs (z:ℝ),h.2])).trans
    apply le_of_eq
    unfold A t
    field_simp
    ring
end TripleRoot

namespace TripleRoot

open Finset Real

theorem tail_aux {J : ℝ} (hj : 0<J) (n : ℕ) (h : J<(n:ℝ)) :
    (∑ k ∈ Icc 1 n, if J<(k:ℝ) then (k:ℝ)⁻¹ else 0) ≤ 1+log n-log J := by
  induction n with
  | zero => simp at h;linarith
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), if_pos h]
    push_cast at h ⊢
    rcases lt_or_ge J (n:ℝ) with hn|hn
    · have hp := hj.trans hn
      have hu := log_le_sub_one_of_pos (div_pos hp (show 0 < (n:ℝ)+1 by positivity))
      rw [log_div hp.ne' (by positivity),
        show (n:ℝ)/((n:ℝ)+1)-1 = -((n:ℝ)+1)⁻¹ by field_simp;ring] at hu
      linarith [ih hn]
    · have hz : (∑ k ∈ Icc 1 n, if J<(k:ℝ) then (k:ℝ)⁻¹ else 0) = 0 := by
        apply sum_eq_zero
        intro i hi
        have hle : (i:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hi).2
        exact if_neg (not_lt.mpr (hle.trans hn))
      have hm : ((n:ℝ)+1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg (α:=ℝ) n)])
      linarith [log_le_log hj h.le]

theorem tail_harmonic {J Q : ℝ} (hj : 0<J) (hh : J≤Q) :
    (∑ k ∈ Icc 1 ⌊Q⌋₊, if J<(k:ℝ) then (k:ℝ)⁻¹ else 0) ≤ 1+log Q-log J := by
  rcases lt_or_ge J (⌊Q⌋₊:ℝ) with h|h
  · exact (tail_aux hj _ h).trans (by
      linarith [log_le_log (hj.trans h) (Nat.floor_le (hj.le.trans hh))])
  rw [sum_eq_zero (by
    intro i hi
    have hle : (i:ℝ) ≤ ⌊Q⌋₊ := by exact_mod_cast (mem_Icc.mp hi).2
    exact if_neg (not_lt.mpr (hle.trans h)))]
  linarith [log_le_log hj hh]

theorem sum_bound {Q J C L : ℝ} (hJ : 0<J) (hQ : J≤Q) (hC : 0≤C) (hL : 0≤L) :
    (∑ k ∈ Icc 1 ⌊Q⌋₊, (2 + if (k:ℝ)≤J then C else L/k)) ≤
      2*Q + C*J + L*(1+log Q-log J) := by
  let S := Icc 1 ⌊Q⌋₊
  have hf : (S.filter (fun k : ℕ ↦ (k:ℝ)≤J)).card ≤ ⌊J⌋₊ := by
    have hh : S.filter (fun k : ℕ ↦ (k:ℝ)≤J) ⊆ Icc 1 ⌊J⌋₊ := by
      intro i hi
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
      exact mem_Icc.mpr ⟨(mem_Icc.mp h₁).1,Nat.le_floor h₂⟩
    simpa using card_le_card hh
  have hh : (∑ k ∈ S, if (k:ℝ)≤J then (1:ℝ) else 0) ≤ J := by
    rw [sum_boole]
    exact (Nat.cast_le.mpr hf).trans (Nat.floor_le hJ.le)
  have he : (∑ _k ∈ S, (2:ℝ)) ≤ 2*Q := by
    simp [S]
    nlinarith [Nat.floor_le (hJ.le.trans hQ)]
  have h : (∑ k ∈ S, (2 + if (k:ℝ)≤J then C else L/k)) =
      (∑ _k ∈ S, (2:ℝ)) + C*(∑ k ∈ S, if (k:ℝ)≤J then (1:ℝ) else 0)
        + L*(∑ k ∈ S, if J<(k:ℝ) then (k:ℝ)⁻¹ else 0) := by
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    by_cases hk : (k:ℝ)≤J
    · simp [hk,not_lt.mpr hk]
    · simp [hk,lt_of_not_ge hk,div_eq_mul_inv]
  exact h.le.trans (add_le_add (add_le_add he (mul_le_mul_of_nonneg_left hh hC))
    (mul_le_mul_of_nonneg_left (tail_harmonic hJ hQ) hL))

theorem band_sum {a B X : ℝ} (ha : 1≤a) (hab : a≤B) (hbx : B≤X) :
    (∑ k ∈ Icc 1 ⌊√(X/B)⌋₊, (2 + if (k:ℝ)≤√(a*X)/B then 3*√(a*X)/a else (3*X/B)/k))
      ≤ 2*√(X/B)+3*(2+log B/2)*X/B := by
  have ha' : 0<a := by linarith
  have hb : 0<B := ha'.trans_le hab
  have hx : 0<X := hb.trans_le hbx
  have hj : √(a*X)/B ≤ √(X/B) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    field_simp
    exact hab
  apply (sum_bound (by positivity) hj (by positivity) (by positivity)).trans
  have he : 3*√(a*X)/a * (√(a*X)/B) = 3*X/B := by
    field_simp
    rw [sq_sqrt (by positivity)]
  rw [he,log_sqrt (by positivity),log_div (by positivity) hb.ne',
    log_div (by positivity) hb.ne',log_sqrt (by positivity),log_mul ha'.ne' hx.ne']
  have hu := mul_nonneg (div_pos hx hb).le (log_nonneg ha)
  field_simp at hu ⊢;linarith
end TripleRoot

namespace TripleRoot
open Finset Real
abbrev Point := ℤ × ℤ

noncomputable def grid (n : ℤ) (X : ℝ) : Finset Point :=
  ((Icc 1 ⌊X⌋) ×ˢ Icc 0 ⌊X⌋).filter
    fun z ↦ z.2 < z.1 ∧ z.1 ∣ z.2^2-n

theorem mem_grid {n m r : ℤ} {X : ℝ} : (m,r) ∈ grid n X ↔
    0 < m ∧ (m:ℝ) ≤ X ∧ (0 ≤ r ∧ r < m) ∧ m ∣ r^2-n := by
  simp only [grid,mem_filter,mem_product,mem_Icc]
  rw [Int.le_floor (z:=m)]
  constructor
  · rintro ⟨⟨⟨hm,hb⟩,⟨hr,_⟩⟩,hl,hd⟩
    exact ⟨hm,hb,⟨hr,hl⟩,hd⟩
  · rintro ⟨hm,hb,⟨hr,hl⟩,hd⟩
    exact ⟨⟨⟨hm,hb⟩,hr,hl.le.trans (Int.le_floor.mpr hb)⟩,hl,hd⟩

theorem each_band {n a v : ℤ} {B X : ℝ} (ha : 0<a) (hb : 0<B) (hX : 0<X)
    (he : B^2=n) {j : ℕ} (hj : 0<j)
    (S : Finset Point) (U : Point → ℤ)
    (hh : ∀ p ∈ S, Record n p.1 p.2 a v j (U p) ∧ (p.1:ℝ)≤X) :
    (S.card:ℝ) ≤ 2+(if (j:ℝ)≤√((a:ℝ)*X)/B then
      3*√((a:ℝ)*X)/a else (3*X/B)/j) := by
  have hi : Set.InjOn U ↑S := by
    rintro ⟨m,r⟩ h ⟨M,R⟩ h' hu
    have hw := (hh _ h').1
    rw [← hu] at hw
    obtain ⟨h₁,h₂⟩ := restore (hh _ h).1 hw
    exact Prod.ext h₁ h₂
  rw [← Finset.card_image_of_injOn hi]
  apply band (c:=(j:ℤ)*v) ha hb hX (by exact_mod_cast hj)
  intro z hz
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hr,hx⟩ := hh _ hp
  have hs := hr.size
  rw [mul_pow,he]
  refine ⟨?_,by rw [add_comm];exact hr.cong⟩
  have hs' : |(U p:ℝ)^2-(n:ℝ)*(j:ℝ)^2| = (a:ℝ)*p.1 := by exact_mod_cast hs
  rw [hs']
  exact mul_le_mul_of_nonneg_left hx (by exact_mod_cast ha.le)

theorem each_root {n a v : ℤ} {B X : ℝ} (ha : 0<a) (hab : (a:ℝ)≤B) (hX : B≤X)
    (he : B^2=n) (S : Finset Point) (K U : Point → ℤ)
    (hh : ∀ p ∈ S, Record n p.1 p.2 a v (K p) (U p) ∧
       (p.1:ℝ)≤X ∧ 0<K p ∧ (K p:ℝ)≤√(X/B)) :
    (S.card:ℝ) ≤ 2*√(X/B)+3*(2+log B/2)*X/B := by
  have h₁ : 1≤(a:ℝ) := by exact_mod_cast (show 1≤a by omega)
  have hb : 0<B := by linarith
  let f := fun p ↦ (K p).toNat
  have hf : ∀ p ∈ S, f p ∈ Icc 1 ⌊√(X/B)⌋₊ := by
    intro p hp
    obtain ⟨_,_,hk,hh'⟩ := hh _ hp
    unfold f
    refine mem_Icc.mpr ⟨by omega,Nat.le_floor ?_⟩
    exact le_trans (le_of_eq (by exact_mod_cast (Int.toNat_of_nonneg hk.le))) hh'
  apply le_trans _ (band_sum h₁ hab hX)
  have hh' := Finset.sum_fiberwise_of_maps_to hf (fun _ ↦ (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hh'
  rw [← hh']
  apply sum_le_sum
  intro j hj
  apply each_band ha hb (hb.trans_le hX) he (mem_Icc.mp hj).1 _ U
  intro p hp
  obtain ⟨hp,hj'⟩ := mem_filter.mp hp
  obtain ⟨h,hx,hk,_⟩ := hh p hp
  unfold f at hj'
  rw [show (j:ℤ)=K p by omega]
  exact ⟨h,hx⟩

theorem count_large {n : ℤ} {B X : ℝ} (hb : 0<B) (he : B^2=n)
    (hs : ∀ u k : ℤ, 0<k → u^2≠n*k^2) (hX : B≤X)
    (S : Finset Point) (hh : ∀ p ∈ S, p ∈ grid n X ∧ B<(p.1:ℝ)) :
    (S.card:ℝ) ≤ ((grid n B).card:ℝ) * (2*√(X/B)+3*(2+log B/2)*X/B) := by
  have hx : ∀ p ∈ S, ∃ a v k u : ℤ, Record n p.1 p.2 a v k u ∧
      (a:ℝ) ≤ B ∧ 0<k ∧ (k:ℝ) ≤ √((p.1:ℝ)/B) := by
    intro p hp
    obtain ⟨h,h'⟩ := hh p hp
    obtain ⟨_,_,hr,hd⟩ := mem_grid.mp h
    exact encode hb he hs h' hr hd
  choose! A V K U h using hx
  let f := fun p ↦ (A p,V p)
  have hf : ∀ p ∈ S, f p ∈ grid n B := by
    intro p hp
    obtain ⟨hr,ha,_,_⟩ := h p hp
    exact mem_grid.mpr ⟨hr.pos,ha,⟨hr.root.1,hr.root.2.1⟩,hr.root.2.2⟩
  have hcf := Finset.sum_fiberwise_of_maps_to hf (fun _ ↦ (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hcf
  rw [← hcf,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  rintro ⟨a,v⟩ hav
  obtain ⟨ha,hab,_,_⟩ := mem_grid.mp hav
  apply each_root (v:=v) ha hab hX he _ K U
  intro p hp
  obtain ⟨hps,hp'⟩ := mem_filter.mp hp
  change (A p,V p)=(a,v) at hp'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp'
  have ht := (mem_grid.mp (hh p hps).1).2.1
  obtain ⟨hr,_,hk,hk'⟩ := h p hps
  exact ⟨hr,ht,hk,hk'.trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ht hb.le))⟩

theorem root_mean {n : ℤ} {B X t : ℝ} (hb : 0<B) (he : B^2=n)
    (hs : ∀ u k : ℤ, 0<k → u^2≠n*k^2) (hX : B≤X)
    (ht : 9+(3:ℝ)/2*log B ≤ t) :
    ((grid n X).card:ℝ) ≤ ((grid n B).card:ℝ)*t*X/B := by
  have hbig := count_large hb he hs hX ((grid n X).filter (fun p ↦ B<(p.1:ℝ)))
    (fun _ hp ↦ mem_filter.mp hp)
  have hsm : ((grid n X).filter (fun p ↦ ¬B<(p.1:ℝ))) ⊆ grid n B := by
    intro p hp
    obtain ⟨hm,hl⟩ := mem_filter.mp hp
    obtain ⟨hm,_,hr,hd⟩ := mem_grid.mp hm
    exact mem_grid.mpr ⟨hm,le_of_not_gt hl,hr,hd⟩
  have hq : 1 ≤ X/B := (le_div_iff₀ hb).mpr (by simpa using hX)
  have hq' : √(X/B) ≤ X/B := by
    apply le_of_sq_le_sq _ (by linarith)
    rw [Real.sq_sqrt (by linarith)]
    nlinarith
  have haux : (2*√(X/B)+3*(2+log B/2)*X/B)+1 ≤ t*X/B := by
    have ht' := mul_le_mul_of_nonneg_right ht (show 0≤X/B by linarith)
    rw [show t*X/B=t*(X/B) by ring,
        show 3*(2+log B/2)*X/B=3*(2+log B/2)*(X/B) by ring]
    linarith
  have hcap := card_le_card hsm
  rw [← Finset.card_filter_add_card_filter_not (s:=grid n X) (fun p ↦ B<(p.1:ℝ)),
    Nat.cast_add]
  apply (add_le_add hbig (Nat.cast_le.mpr hcap)).trans
  rw [← mul_add_one, show ((grid n B).card:ℝ)*t*X/B = ((grid n B).card:ℝ)*(t*X/B) by ring]
  exact mul_le_mul_of_nonneg_left haux (by positivity)
end TripleRoot

namespace TripleRoot
open Finset

theorem sqfree_dvd {n : ℕ} (hn : Squarefree n) {u : ℤ}
    (h : ∀ p : ℕ, p.Prime → p ∣ n → (p:ℤ) ∣ u) : (n:ℤ) ∣ u := by
  rw [Int.natCast_dvd]
  by_cases he : u.natAbs=0
  · simp [he]
  have hi : n.primeFactors ⊆ u.natAbs.primeFactors := by
    intro p hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hp,Int.natCast_dvd.mp (h p hp hd),he⟩
  calc
    n = ∏ p ∈ n.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hn).symm
    _ ∣ ∏ p ∈ u.natAbs.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hi
    _ ∣ u.natAbs := Nat.prod_primeFactors_dvd _

theorem cancelprime {n p : ℕ} (hn : Squarefree n) (hp : p.Prime) (hd : p ∣ n)
    {a x : ℤ} (he : a^2+x^2=n) : ¬ (p:ℤ) ∣ a := by
  intro ha
  have hp' : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have ht : (p:ℤ) ∣ x^2 := by
    rw [show x^2=(n:ℤ)-a^2 by linarith]
    exact dvd_sub (Int.ofNat_dvd.mpr hd) (ha.trans (dvd_pow_self a (by decide : 2≠0)))
  have hx := hp'.dvd_of_dvd_pow ht
  have hu : (p:ℤ)*p ∣ (n:ℤ) := by
    rw [← he,sq,sq]
    exact dvd_add (mul_dvd_mul ha ha) (mul_dvd_mul hx hx)
  exact Nat.squarefree_iff_prime_squarefree.mp hn p hp (by exact_mod_cast hu)

theorem det_factor {n p : ℕ} (hd : p ∣ n) {a x b y : ℤ}
    (ha : a^2+x^2=n) (hb : b^2+y^2=n) :
    (p:ℤ) ∣ (x*b-y*a)*(x*b+y*a) := by
  apply dvd_trans (Int.ofNat_dvd.mpr hd)
  exact ⟨b^2-a^2,by linear_combination b^2*ha-a^2*hb⟩

theorem det_mod {n : ℕ} (hn : Squarefree n) {a x b y c z : ℤ}
    (ha : a^2+x^2=n) (hb : b^2+y^2=n) (hc : c^2+z^2=n)
    (hg : Int.gcd n (x*c-z*a) = Int.gcd n (y*c-z*b)) :
    (n:ℤ) ∣ x*b-y*a := by
  apply sqfree_dvd hn
  intro p hp hd
  have hp' : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have he : (p:ℤ) ∣ x*c-z*a ↔ (p:ℤ) ∣ y*c-z*b := by
    constructor
    · intro ht
      have hh := Int.dvd_coe_gcd (Int.ofNat_dvd.mpr hd) ht
      rw [hg] at hh
      exact hh.trans (Int.gcd_dvd_right ..)
    · intro ht
      have hh := Int.dvd_coe_gcd (Int.ofNat_dvd.mpr hd) ht
      rw [← hg] at hh
      exact hh.trans (Int.gcd_dvd_right ..)
  have hd' : (p:ℤ) ∣ (x*b-y*a)*c := by
    by_cases h : (p:ℤ) ∣ x*c-z*a
    · rw [show (x*b-y*a)*c = (x*c-z*a)*b-(y*c-z*b)*a by ring]
      exact dvd_sub (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left (he.mp h) _)
    · have hu := (hp'.dvd_or_dvd (det_factor hd ha hc)).resolve_left h
      have hv := (hp'.dvd_or_dvd (det_factor hd hb hc)).resolve_left (mt he.mpr h)
      rw [show (x*b-y*a)*c = (x*c+z*a)*b-(y*c+z*b)*a by ring]
      exact dvd_sub (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_left hv _)
  exact (hp'.dvd_or_dvd hd').resolve_right (cancelprime hn hp hd hc)

theorem det_inj {n : ℕ} (hn : Squarefree n) {a x b y c z : ℤ}
    (ha : a^2+x^2=n) (hb : b^2+y^2=n) (hc : c^2+z^2=n)
    (h₁ : 0<a) (h₂ : 0<b) (hx : 2*|x|≤a) (hy : 2*|y|≤b)
    (hg : Int.gcd n (x*c-z*a) = Int.gcd n (y*c-z*b)) :
    a=b ∧ x=y := by
  have hd := det_mod hn ha hb hc hg
  have ht : a*b ≤ (n:ℤ) := by nlinarith [sq_nonneg (a-b)]
  have hx' : 2*|x*b|≤a*b := by
    rw [abs_mul,abs_of_pos h₂]
    nlinarith [mul_le_mul_of_nonneg_right hx h₂.le]
  have hy' : 2*|y*a|≤a*b := by
    rw [abs_mul,abs_of_pos h₁]
    nlinarith [mul_le_mul_of_nonneg_right hy h₁.le]
  have hlu : |x*b-y*a| < (n:ℤ) := by
    by_cases he : a*b=(n:ℤ)
    · have hz : x=0 := by nlinarith [sq_nonneg (a-b)]
      have hw : y=0 := by nlinarith [sq_nonneg (a-b)]
      rw [hz,hw]
      simp
      exact Nat.pos_of_ne_zero hn.ne_zero
    · linarith [lt_of_le_of_ne ht he,abs_sub (x*b) (y*a)]
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by rw [Int.natAbs_natCast, ← Nat.cast_lt (α:=ℤ), Int.natCast_natAbs]; exact hlu)
  have he : (n:ℤ)*(b^2-a^2)=0 := by
    linear_combination (x*b+y*a)*hz-b^2*ha+a^2*hb
  have hh := (mul_eq_zero.mp he).resolve_left (by exact_mod_cast hn.ne_zero)
  have hab : a=b := by nlinarith
  subst b
  exact ⟨rfl,mul_right_cancel₀ h₁.ne' (sub_eq_zero.mp hz)⟩
end TripleRoot

namespace TripleRoot
open Finset OMA.S_oeis_a393710

theorem dual {n : ℕ} (hn : n≠0) (S : Finset Point) (f : Point → ℕ)
    (hd : ∀ p ∈ S, f p ∣ n) (hi : Set.InjOn f ↑S)
    (hsep : ∀ p ∈ S, ∀ q ∈ S, f p * f q ≠ n) :
    2*S.card≤n.divisors.card := by
  let g : Point × Bool → ℕ := fun t ↦ if t.2 then f t.1 else n/f t.1
  have hr : ∀ p ∈ S, f p*(n/f p)=n := fun p hp ↦ Nat.mul_div_cancel' (hd p hp)
  have h : (S ×ˢ (univ : Finset Bool)).card ≤ n.divisors.card := by
    apply card_le_card_of_injOn g
    · rintro ⟨p,b⟩ ht
      have hp := (mem_product.mp ht).1
      apply Nat.mem_divisors.mpr
      refine ⟨?_,hn⟩
      cases b
      · exact ⟨f p,by simpa [g,mul_comm] using (hr p hp).symm⟩
      · exact hd p hp
    rintro ⟨p,b⟩ hp ⟨q,c⟩ hq he
    have hp' := (mem_product.mp hp).1
    have hq' := (mem_product.mp hq).1
    cases b <;> cases c <;> simp only [g,Bool.false_eq_true,if_false,if_true] at he
    · have hh := Nat.div_div_self (hd p hp') hn
      rw [he,Nat.div_div_self (hd q hq') hn] at hh
      exact Prod.ext (hi hp' hq' hh.symm) rfl
    · exact False.elim (hsep p hp' q hq' (by rw [← he,hr p hp']))
    · exact False.elim (hsep q hq' p hp' (by rw [he,hr q hq']))
    · exact Prod.ext (hi hp' hq' he) rfl
  simpa [mul_comm] using h

theorem zero_half {n : ℕ} (hn : 1<n) (hs : Squarefree n) {B : ℝ} (he : B^2=n)
    (S : Finset Point) (hS : ∀ p ∈ S, p ∈ grid n B ∧ p.2=0) :
    2*S.card ≤ n.divisors.card := by
  let f := fun p : Point ↦ p.1.toNat
  have hv : ∀ p ∈ S, (f p:ℤ)=p.1 ∧ f p ∣ n ∧ (f p)^2<n := by
    rintro ⟨m,r⟩ hh
    obtain ⟨hh,hz⟩ := hS _ hh
    obtain ⟨hm,hb,_,hd⟩ := mem_grid.mp hh
    change r=0 at hz
    subst r
    have h : (m.toNat:ℤ)=m := Int.toNat_of_nonneg hm.le
    have h' : m.toNat ∣ n := by
      rw [← Int.ofNat_dvd,h]
      simpa using hd
    have ht : (m.toNat:ℝ) ≤ B := by
      exact le_trans (le_of_eq (by exact_mod_cast h)) hb
    have ht' : m.toNat^2 ≤ n := by
      exact_mod_cast ((pow_le_pow_left₀ (by positivity) ht 2).trans he.le)
    have hw : m.toNat^2 ≠ n := by
      intro hw
      have hf : Squarefree (m.toNat^2) := hw.symm ▸ hs
      have hne : m.toNat ≠ 1 := by intro he';rw [he'] at hw;norm_num at hw;omega
      exact absurd ((Nat.squarefree_pow_iff hne (by decide : 2≠0)).mp hf).2 (by decide)
    exact ⟨h,h',lt_of_le_of_ne ht' hw⟩
  apply dual hs.ne_zero S f (fun p hp ↦ (hv p hp).2.1)
  · intro p hp q hq he'
    have hh := (hv p hp).1
    rw [he',(hv q hq).1] at hh
    exact Prod.ext hh.symm ((hS p hp).2.trans (hS q hq).2.symm)
  · intro p hp q hq h
    have := (hv p hp).2.2
    have := (hv q hq).2.2
    rcases le_total (f p) (f q) with hl|hl <;> nlinarith

def signRoot (p : Point) : ℤ := if 2*p.2≤p.1 then p.2 else p.2-p.1

theorem sign_help {n : ℕ} {B : ℝ} {p : Point} (h : p ∈ grid n B) :
    2*|signRoot p|≤p.1 ∧ (p.1 ∣ signRoot p ^2-(n:ℤ)) := by
  obtain ⟨_,_,hr,hd⟩ := mem_grid.mp h
  unfold signRoot
  split
  · exact ⟨by rw [abs_of_nonneg hr.1];omega,hd⟩
  · refine ⟨by rw [abs_of_nonpos (by omega)];omega,?_⟩
    obtain ⟨w,hw⟩ := hd
    exact ⟨w + p.1 - 2*p.2,by linarith⟩

theorem sign_inj {p q : Point} (hp : 0≤p.2 ∧ p.2<p.1) (hq : 0≤q.2 ∧ q.2<q.1)
    (he : p.1=q.1) (hu : signRoot p=signRoot q) : p=q := by
  apply Prod.ext he
  unfold signRoot at hu
  split_ifs at hu <;> omega

theorem sq4 (x : ℤ) : x^2%4=0 ∨ x^2%4=1 := by
  rw [sq,Int.mul_emod]
  have hl : 0≤x%4 := by omega
  have hh : x%4≤3 := by omega
  interval_cases x%4 <;> decide


theorem boundary {n : ℕ} (hs : Squarefree n) {B : ℝ}
    (S : Finset Point) (hS : ∀ p ∈ S, p ∈ grid n B ∧ p.1^2+signRoot p^2=n) :
    S.card≤n.divisors.card ∧ (n%4=2 ∨ n%4=3 → 2*S.card≤n.divisors.card) := by
  rcases S.eq_empty_or_nonempty with rfl|hn
  · simp
  obtain ⟨r,hr⟩ := hn
  have hc := (hS r hr).2
  let f : Point → ℕ := fun p ↦ Int.gcd n (signRoot p*r.1-signRoot r*p.1)
  have hd : ∀ p ∈ S, f p ∣ n :=
    fun p _ ↦ Int.ofNat_dvd.mp (Int.gcd_dvd_left ..)
  have hi : Set.InjOn f ↑S := by
    intro p hp q hq he
    have h := (hS p hp).1
    have h' := (hS q hq).1
    obtain ⟨h₁,h₂⟩ := det_inj hs (hS p hp).2 (hS q hq).2 hc
      (mem_grid.mp h).1 (mem_grid.mp h').1 (sign_help h).1 (sign_help h').1 he
    exact sign_inj (mem_grid.mp h).2.2.1 (mem_grid.mp h').2.2.1 h₁ h₂
  refine ⟨card_le_card_of_injOn f (fun p hp ↦ Nat.mem_divisors.mpr ⟨hd p hp,hs.ne_zero⟩) hi,?_⟩
  rintro (he|he)
  · have ht : 2 ∣ n := by omega
    have heven : ∀ p ∈ S, 2 ∣ f p := by
      intro p hp
      have hu := det_factor ht (hS p hp).2 hc
      have h2 : Prime ((2:ℕ):ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
      apply Int.ofNat_dvd.mp
      apply Int.dvd_coe_gcd (Int.ofNat_dvd.mpr ht)
      rcases h2.dvd_or_dvd hu with h|h
      · exact h
      · omega
    apply dual hs.ne_zero S f hd hi
    intro p hp q hq hh
    apply Nat.squarefree_iff_prime_squarefree.mp hs 2 (by decide)
    rw [← hh]
    exact mul_dvd_mul (heven p hp) (heven q hq)
  · have := sq4 r.1
    have := sq4 (signRoot r)
    omega
end TripleRoot

namespace TripleRoot
open Finset OMA.S_oeis_a393710

abbrev Slot := Triple × Bool × Bool

def decode (s : Slot) : Point :=
  let y : ℤ := if s.2.1 then s.1.2.1 else s.1.2.2
  (y, if s.2.2 then s.1.1 else y - s.1.1)

theorem mint {n : ℕ} {x y z : ℤ} (hx : 0<x) (hy : x<y) (hz : y<z)
    (he : x^2+y*z=n) : (x.toNat,y.toNat,z.toNat) ∈ sol n := by
  refine mem.mpr ⟨by omega,by omega,by omega,?_⟩
  rw [← Nat.cast_inj (R:=ℤ),Nat.cast_add,Nat.cast_pow,Nat.cast_mul,
    Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),
    Int.toNat_of_nonneg (by omega)]
  exact he

theorem interior {n : ℕ} {B : ℝ} (he : B^2=n) {p : Point} (hp : p ∈ grid n B)
    (hr : p.2≠0) (hh : p.1^2+signRoot p^2≠n) :
    ∃ s ∈ sol n ×ˢ (univ : Finset Bool) ×ˢ (univ : Finset Bool), decode s=p := by
  let x := |signRoot p|
  obtain ⟨ha,hb,hs,_⟩ := mem_grid.mp hp
  have hx : 0<x := by
    unfold x signRoot
    split
    · exact abs_pos.mpr hr
    · exact abs_pos.mpr (by omega)
  obtain ⟨ht,hd⟩ := sign_help hp
  change 2*x≤p.1 at ht
  have hxa : x<p.1 := by omega
  have hs' : x^2 = signRoot p^2 := sq_abs _
  obtain ⟨k,hk⟩ := hd
  let z := -k
  have hz : x^2+p.1*z=n := by unfold z; linarith
  have hn : p.1^2≤(n:ℤ) := by
    have := (pow_le_pow_left₀ (by exact_mod_cast ha.le) hb 2).trans he.le
    exact_mod_cast this
  have hz' : x<z := by
    apply lt_of_mul_lt_mul_left _ ha.le
    nlinarith [mul_lt_mul_of_pos_left hxa hx, mul_le_mul_of_nonneg_left ht ha.le]
  have ht' : p.1≠z := by intro hw;rw [← hw] at hz;apply hh;linarith
  have hroot : ∃ b : Bool, (if b then (x.toNat:ℤ) else p.1-x.toNat)=p.2 := by
    rw [Int.toNat_of_nonneg hx.le]
    unfold x signRoot
    split
    · exact ⟨true,by simp [abs_of_nonneg hs.1]⟩
    · exact ⟨false,by simp [abs_of_nonpos (by omega : p.2-p.1≤0)]⟩
  obtain ⟨b,hb⟩ := hroot
  rcases lt_or_gt_of_ne ht' with h|h
  · refine ⟨((x.toNat,p.1.toNat,z.toNat),true,b),?_,?_⟩
    · exact mem_product.mpr ⟨mint hx hxa h hz,by simp⟩
    · simp only [decode, if_true, Int.toNat_of_nonneg ha.le, hb]
  · refine ⟨((x.toNat,z.toNat,p.1.toNat),false,b),?_,?_⟩
    · exact mem_product.mpr ⟨mint hx hz' h (by rw [mul_comm z];exact hz),by simp⟩
    · simp only [decode, Bool.false_eq_true,if_false,Int.toNat_of_nonneg ha.le,hb]

theorem divisor_count {n : ℕ} (hs : Squarefree n) :
    n.divisors.card = 2^n.primeFactors.card := by
  rw [Nat.card_divisors hs.ne_zero,← Finset.prod_const]
  apply prod_congr rfl
  intro p hp
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  rw [Nat.factorization_eq_one_of_squarefree hs hp hd]

theorem root_upper {n : ℕ} (hn : 1<n) (hs : Squarefree n) {B : ℝ} (he : B^2=n) :
    (grid n B).card ≤ 4*a n + 2*2^n.primeFactors.card ∧
    (n%4=2 ∨ n%4=3 → (grid n B).card≤4*a n + 2^n.primeFactors.card) := by
  let G := grid n B
  let Z := fun p : Point ↦ p.2=0
  let T := fun p : Point ↦ p.1^2+signRoot p^2=(n:ℤ)
  let E := G.filter (fun p ↦ ¬Z p)
  have h₀ := zero_half hn hs he (G.filter Z) (fun _ h ↦ mem_filter.mp h)
  have h₁ := boundary (B:=B) hs (E.filter T) (by
    intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact ⟨(mem_filter.mp h).1,h'⟩)
  have h₂ : (E.filter (fun p ↦ ¬T p)).card ≤ 4*a n := by
    have h : Set.SurjOn decode (↑(sol n ×ˢ (univ : Finset Bool) ×ˢ (univ : Finset Bool)))
        (↑(E.filter (fun p ↦ ¬T p))) := by
      intro p hp
      obtain ⟨hp,ht⟩ := mem_filter.mp hp
      obtain ⟨hp,hr⟩ := mem_filter.mp hp
      exact interior he hp hr ht
    simpa [a,sol,mul_comm] using Finset.card_le_card_of_surjOn decode h
  rw [← divisor_count hs]
  have hv : (G.filter Z).card+E.card=G.card :=
    Finset.card_filter_add_card_filter_not Z
  have hw := Finset.card_filter_add_card_filter_not (s:=E) T
  change G.card ≤ _ ∧ (_ → G.card ≤ _)
  constructor
  · omega
  intro ho
  have := h₁.2 ho
  omega
end TripleRoot

namespace TripleRoot
open Finset Real OMA.S_oeis_a393710

abbrev cutoff : ℕ := 10^16
def smallPrimes : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43}

theorem product_lb {n : ℕ} (hs : Squarefree n) (hh : 14≤n.primeFactors.card) :
    cutoff * 16^(n.primeFactors.card-14) ≤ n := by
  let S := n.primeFactors
  let T := smallPrimes
  have he : T.card=14 := by decide
  have hf : (∏ p ∈ T, p) = 13082761331670030 := by decide
  have h1 : (∏ p ∈ T \ S, p) ≤ 43^(T \ S).card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod' (fun p hp ↦ ?_)
    have h := (mem_sdiff.mp hp).1
    simp [T,smallPrimes] at h
    omega
  have h2 : 43^(S \ T).card ≤ (∏ p ∈ S \ T, p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod' (fun p hp ↦ ?_)
    obtain ⟨hp,hq⟩ := mem_sdiff.mp hp
    have ht := (Nat.mem_primeFactors.mp hp).1
    by_contra! hlt
    interval_cases p <;> first | solve | exact hq (by decide) | norm_num at ht
  have hi := prod_inter_mul_prod_sdiff S T (fun p ↦ p)
  have hj := prod_inter_mul_prod_sdiff T S (fun p ↦ p)
  rw [inter_comm T S, hf] at hj
  rw [show (∏ p ∈ S, p)=n from Nat.prod_primeFactors_of_squarefree hs] at hi
  have h3 := card_sdiff_add_card_inter S T
  have h4 := card_sdiff_add_card_inter T S
  rw [inter_comm T S] at h4
  change 14≤S.card at hh
  have h5 : (S \ T).card = S.card-14+(T \ S).card := by omega
  change cutoff*16^(S.card-14) ≤ n
  apply le_of_mul_le_mul_right _ (by positivity : 0<43^(T \ S).card)
  calc
    _ ≤ 13082761331670030*43^(S.card-14)*43^(T \ S).card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _))
    _ = 13082761331670030*43^(S \ T).card := by rw [h5,pow_add,mul_assoc]
    _ ≤ 13082761331670030*(∏ p ∈ S \ T, p) := Nat.mul_le_mul_left _ h2
    _ = n*(∏ p ∈ T \ S, p) := by rw [← hj,← hi];ring
    _ ≤ _ := Nat.mul_le_mul_left n h1

theorem power_scale {n : ℕ} (hn : cutoff≤n) :
    ∃ u : ℝ, 1≤u ∧ (n:ℝ)=(cutoff:ℝ)*u^16 := by
  have ht : 0 < (cutoff:ℝ) := by norm_num [cutoff]
  let x := (n:ℝ)/cutoff
  have hx : 1≤x := by apply (le_div_iff₀ ht).mpr; rw [one_mul];exact_mod_cast hn
  refine ⟨x^((1:ℝ)/16),one_le_rpow hx (by norm_num),?_⟩
  rw [← Real.rpow_mul_natCast (by linarith : 0≤x),show ((1:ℝ)/16)*(↑(16:ℕ):ℝ) = 1 by norm_num,
     Real.rpow_one]
  unfold x
  field_simp

theorem factor_bound {n : ℕ} (hs : Squarefree n) {u : ℝ} (hu : 1≤u)
    (he : (n:ℝ)=(cutoff:ℝ)*u^16) :
    (2:ℝ)^n.primeFactors.card ≤ 16384*u^4 := by
  have ht : 0 < (cutoff:ℝ) := by norm_num [cutoff]
  rcases le_total n.primeFactors.card 14 with h|h
  · have hb := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) h
    have hh := one_le_pow₀ (n:=4) hu
    linarith
  let k := n.primeFactors.card-14
  have hp : (cutoff:ℝ)*16^k ≤ n := by exact_mod_cast product_lb hs h
  rw [he] at hp
  have hk : (2:ℝ)^k ≤ u^4 := by
    apply le_of_pow_le_pow_left₀ (by decide : 4≠0) (by positivity)
    rw [← pow_mul, ← pow_mul, mul_comm k, pow_mul (2:ℝ)]
    simpa only [show (2:ℝ)^4=16 by norm_num,show (4:ℕ)*4=16 by decide] using le_of_mul_le_mul_left hp ht
  rw [show n.primeFactors.card = 14+k by unfold k;omega,pow_add]
  norm_num
  linarith

theorem start_exp : 38<log (4*(cutoff:ℝ)) ∧ log (4*(cutoff:ℝ))<39 := by
  have hh : 0 < 4*(cutoff:ℝ) := by norm_num [cutoff]
  rw [Real.lt_log_iff_exp_lt hh, Real.log_lt_iff_lt_exp hh]
  constructor
  · rw [show (38:ℝ)=↑(38:ℕ)*1 by norm_num,exp_nat_mul]
    apply lt_trans (pow_lt_pow_left₀
      (show Real.exp 1 < 2.72 by linarith [Real.exp_one_lt_d9])
      (Real.exp_pos _).le (by decide : 38≠0))
    norm_num [cutoff]
  · rw [show (39:ℝ)=↑(39:ℕ)*1 by norm_num,exp_nat_mul]
    apply lt_trans _ (pow_lt_pow_left₀
      (show 2.7 < Real.exp 1 by linarith [Real.exp_one_gt_d9])
      (by norm_num) (by decide : 39≠0))
    norm_num [cutoff]

theorem logbounds {n : ℕ} (hn : cutoff≤n) {u : ℝ} (hu : 1≤u)
    (he : (n:ℝ)=(cutoff:ℝ)*u^16) : 38<log (4*(n:ℝ)) ∧ log (4*(n:ℝ)) ≤ 39*u := by
  have hh : 0 < 4*(cutoff:ℝ) := by norm_num [cutoff]
  constructor
  · exact start_exp.1.trans_le (Real.log_le_log hh (by exact_mod_cast Nat.mul_le_mul_left 4 hn))
  rw [he,← mul_assoc,Real.log_mul hh.ne' (by positivity),log_pow]
  have hh' := start_exp.2;push_cast at hh' ⊢
  linarith [hh',Real.log_le_sub_one_of_pos (by linarith : 0<u)]

noncomputable def height (n : ℕ) := (grid n (√(n:ℝ))).card

def Lower : Prop := ∀ n : ℕ, cutoff≤n → Squarefree n →
    √(n:ℝ) < (height n:ℝ)*(4*(log (4*(n:ℝ)))^2)

theorem height_lower (hl : Lower) {n : ℕ} (hn : cutoff≤n) (hs : Squarefree n)
    {u : ℝ} (hu : 1≤u) (he : (n:ℝ)=(cutoff:ℝ)*u^16) :
    16400*u^6 < (height n:ℝ) := by
  obtain ⟨ha,hb⟩ := logbounds hn hu he
  have ht : √(n:ℝ)=10^8*u^8 := by
    apply Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity) |>.mpr
    rw [he]
    norm_num [cutoff]
    ring
  have hh := hl n hn hs
  rw [ht] at hh
  have hp := hh.trans_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith) hb 2) (by norm_num : (0:ℝ)≤4)) (by positivity))
  apply lt_of_mul_lt_mul_right _ (by positivity : 0≤(6084:ℝ)*u^2)
  linarith [pow_nonneg (by linarith : 0≤u) 8]

theorem sharp_squarefree (hl : Lower) {n : ℕ} (hn : cutoff≤n) (hs : Squarefree n)
    (ho : n%4=2 ∨ n%4=3) : 2≤a n := by
  have hn' : 1<n := by exact lt_of_lt_of_le (by decide : 1<cutoff) hn
  obtain ⟨u,hu,he⟩ := power_scale hn
  have h₁ := height_lower hl hn hs hu he
  have h₂ := factor_bound hs hu he
  have h₃ : (height n:ℝ) ≤ 4*(a n:ℝ)+2^n.primeFactors.card := by
    unfold height
    exact_mod_cast (root_upper hn' hs (Real.sq_sqrt (Nat.cast_nonneg n))).2 ho
  by_contra! he'
  have hz : (a n:ℝ) ≤ 1 := by exact_mod_cast (show a n≤1 by omega)
  linarith [pow_le_pow_right₀ hu (by decide : 4≤6),one_le_pow₀ (n:=4) hu]

theorem all_growth (hl : Lower) : ∀ T : ℕ, {n : ℕ | a n=T}.Finite := by
  apply growth
  intro T
  refine ⟨cutoff*(T+2)^16,?_⟩
  intro n hbig hs
  have hn : cutoff≤n := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hbig.le
  have hn' : 1<n := by exact lt_of_lt_of_le (by decide : 1<cutoff) hn
  obtain ⟨u,hu,he⟩ := power_scale hn
  have h₁ := height_lower hl hn hs hu he
  have h₂ := factor_bound hs hu he
  have h₃ : (height n:ℝ) ≤ 4*(a n:ℝ)+2*2^n.primeFactors.card := by
    unfold height
    exact_mod_cast (root_upper hn' hs (Real.sq_sqrt (Nat.cast_nonneg n))).1
  have hm : (T:ℝ)+2 < u := by
    apply lt_of_pow_lt_pow_left₀ 16 (by positivity)
    apply lt_of_mul_lt_mul_left _ (by positivity : 0≤(cutoff:ℝ))
    rw [← he]
    exact_mod_cast hbig
  have hm' : (2:ℝ)≤u := by linarith [Nat.cast_nonneg (α:=ℝ) T]
  have hh : 4*u^4≤u^6 := by
    rw [show (6:ℕ)=2+4 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hu' := pow_le_pow_right₀ hu (by decide : 1≤4)
  by_contra! ht
  have h4 : (a n:ℝ)≤T := by exact_mod_cast ht
  linarith
end TripleRoot

namespace TripleRoot
open OMA.S_oeis_a393710

def candidate (n : ℕ) : Prop :=
  ∃ s d : ℕ, 0<s ∧ s≤100000001 ∧ d%2=1 ∧ d ∣ s ∧
    (n=s^2+d ∨ n+d=s^2 ∨ n=s^2+2*d ∨ n+2*d=s^2)

def Prefix : Prop := a 1482=1 ∧ a 1722=0 ∧
  ∀ n : ℕ, 1482<n → n≤200000 → n≠1722 → 2≤a n

def Window : Prop := ∀ n : ℕ, 200000<n → n≤cutoff → (n%4=2 ∨ n%4=3) →
  candidate n → ∃ p r : ℕ, p≤311 ∧ p%2=1 ∧ ¬p ∣ r ∧ r^2 ≡ n [MOD p]

theorem easy {n : ℕ} (hn : 1482<n) (ho : n%4=0 ∨ n%4=1) : 2≤a n := by
  rcases ho with h|h
  · rcases (show n%8=0 ∨ n%8=4 by omega) with hh|hh
    · obtain ⟨z,hz⟩ := block (n:=n) (by decide : 0<2) (by decide : 2<4)
        (by unfold Nat.ModEq;norm_num;omega) (by omega)
      obtain ⟨w,hw⟩ := block (n:=n) (by decide : 0<4) (by decide : 4<8)
        (by unfold Nat.ModEq;norm_num;omega) (by omega)
      exact pair hz hw (Or.inl (by decide))
    · obtain ⟨z,hz⟩ := block (n:=n) (by decide : 0<2) (by decide : 2<8)
        (by unfold Nat.ModEq;norm_num;omega) (by omega)
      obtain ⟨w,hw⟩ := block (n:=n) (by decide : 0<6) (by decide : 6<8)
        (by unfold Nat.ModEq;norm_num;omega) (by omega)
      exact pair hz hw (Or.inl (by decide))
  · obtain ⟨z,hz⟩ := block (n:=n) (by decide : 0<1) (by decide : 1<4)
      (by unfold Nat.ModEq;norm_num;omega) (by omega)
    obtain ⟨w,hw⟩ := block (n:=n) (by decide : 0<3) (by decide : 3<4)
      (by unfold Nat.ModEq;norm_num;omega) (by omega)
    exact pair hz hw (Or.inl (by decide))

theorem sqmod (x : ℕ) : x^2%4=x%2 := by
  rw [Nat.pow_mod]
  rcases (show x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 by omega) with h|h|h|h <;>
    rw [h] <;> norm_num <;> omega

theorem sqgap {n s d : ℕ} (h : n=s^2+d ∨ n+d=s^2 ∨ n=s^2+2*d ∨ n+2*d=s^2) :
    s^2 ≡ n [MOD d] := by
  have ht : 2*d ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have hu : d ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  rcases h with h|h|h|h
  · rw [h]
    simp
  · rw [← h]
    simp
  · rw [h]
    simp
  · rw [← h]
    simp

theorem last_even {n m s t u v : ℕ} (hm : 9 ≤ m) (hn : m^2≤n)
    (hs₀ : 0<s) (ht₀ : 0<t) (hs : s≤100000001) (ht : t≤100000001)
    (hu : u%2=1) (hv : v%2=1) (he : u+2*v=2*m+1)
    (ha : n=s^2+u ∨ n+u=s^2) (hb : n=t^2+2*v ∨ n+2*v=t^2) :
    candidate n ∨ 2≤a n := by
  have hl : ∀ d : ℕ, 3*d≤2*m+1 → 2*d^2≤n := by
    intro d h
    nlinarith [Nat.pow_le_pow_left h 2]
  rcases le_total u v with h|h
  · have hd : n=s^2+u ∨ n+u=s^2 ∨ n=s^2+2*u ∨ n+2*u=s^2 := by tauto
    by_cases hx : u ∣ s
    · exact Or.inl ⟨s,u,hs₀,hs,hu,hx,hd⟩
    exact Or.inr (opposite hu hx (sqgap hd) (hl u (by omega)))
  · have hd : n=t^2+v ∨ n+v=t^2 ∨ n=t^2+2*v ∨ n+2*v=t^2 := by tauto
    by_cases hx : v ∣ t
    · exact Or.inl ⟨t,v,ht₀,ht,hv,hx,hd⟩
    exact Or.inr (opposite hv hx (sqgap hd) (hl v (by omega)))

set_option maxHeartbeats 400000 in
theorem last_odd {n s : ℕ} (hn : 200000<n) (ho : n%4=3)
    (hs : 9 ≤ s) (hl : s≤100000001) (ha : n ≤ s^2+s) (hb : s^2 ≤ n+s) :
    candidate n ∨ 2≤a n := by
  have h4 := sqmod s
  have hh : ∃ d : ℕ, d%2=1 ∧ d ≤ s ∧
      ((n=s^2+d ∨ n+d=s^2) ∨ ((n=s^2+2*d ∨ n+2*d=s^2) ∧ 2*d ≤ s)) := by
    rcases le_total (s^2) n with ht|ht
    · by_cases he : s%2=0
      · exact ⟨n-s^2,by omega,by omega,by omega⟩
      exact ⟨(n-s^2)/2,by omega,by omega,by omega⟩
    · by_cases he : s%2=0
      · exact ⟨s^2-n,by omega,by omega,by omega⟩
      exact ⟨(s^2-n)/2,by omega,by omega,by omega⟩
  obtain ⟨d,hd,hd',h⟩ := hh
  have hq : n=s^2+d ∨ n+d=s^2 ∨ n=s^2+2*d ∨ n+2*d=s^2 := by tauto
  by_cases hz : d ∣ s
  · exact Or.inl ⟨s,d,by omega,hl,hd,hz,hq⟩
  right
  have hne : d≠s := by rintro rfl;exact hz dvd_rfl
  have hlt : d < s := by omega
  have hx : 0 < s%d := Nat.pos_of_ne_zero (fun h ↦ hz (Nat.dvd_of_mod_eq_zero h))
  have hy : s%d<d := Nat.mod_lt s (by omega)
  have hb' : s%d ≤ s-d := by
    have h₁ := Nat.mod_add_div s d
    have h₂ : d≤d*(s/d) := Nat.le_mul_of_pos_right _ (Nat.div_pos hd' (by omega))
    omega
  have hw : (s%d)^2+d^2<n := by
    have hle := Nat.pow_le_pow_left hb' 2
    have ht := Nat.sub_add_cancel hd'
    have hpos : 0<d := by omega
    rcases h with h|h
    · have h₁ : 1 ≤ s-d := by omega
      have hq : s^2 ≤ n+d := by omega
      linarith only [hle,hq,hpos,Nat.pow_le_pow_left (le_of_eq ht) 2, Nat.mul_le_mul_left d h₁]
    · have h₁ : 2 ≤ s-d := by omega
      have hq : s^2 ≤ n+2*d := by omega
      linarith only [hle,hq,hpos,Nat.pow_le_pow_left (le_of_eq ht) 2,Nat.mul_le_mul_left d h₁]
  obtain ⟨z,hz'⟩ := block hx hy (((Nat.mod_modEq s d).pow 2).trans (sqgap hq)) hw
  obtain ⟨w,hw'⟩ := block (n:=n) (by decide : 0<1) (by decide : 1<2)
    (by unfold Nat.ModEq;norm_num;omega) (by omega)
  exact pair hz' hw' (Or.inr (by omega))

end TripleRoot

namespace TripleRoot
open OMA.S_oeis_a393710

set_option maxHeartbeats 400000 in
theorem screen {n : ℕ} (hn : 200000<n) (hu : n≤cutoff)
    (ho : n%4=2 ∨ n%4=3) : candidate n ∨ 2≤a n := by
  let m := Nat.sqrt n
  have hm : 9 ≤ m := Nat.le_sqrt'.mpr (by omega)
  have hh : m≤100000000 := by
    have hh' : 100000000^2=cutoff := by decide
    exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp ((Nat.sqrt_le' n).trans (hu.trans hh'.ge))
  have h₁ : m^2≤n := Nat.sqrt_le' n
  have h₂ : n<(m+1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
  have h₃ : (m+1)^2=m^2+2*m+1 := by ring
  have hs := sqmod m
  have hs' := sqmod (m+1)
  rcases ho with he|he
  · rcases (show m%2=0 ∨ m%2=1 by omega) with h|h
    · exact last_even (s:=m+1) (t:=m) (u:=(m+1)^2-n) (v:=(n-m^2)/2)
        hm h₁ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact last_even (s:=m) (t:=m+1) (u:=n-m^2) (v:=((m+1)^2-n)/2)
        hm h₁ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rcases le_or_gt n (m^2+m) with h|h
    · exact last_odd hn he hm (by omega) h (by omega)
    · exact last_odd (s:=m+1) hn he (by omega) (by omega) (by omega) (by omega)

theorem through (h₁ : Prefix) (h₂ : Window) {n : ℕ} (hn : 1482<n)
    (hu : n≤cutoff) (hne : n≠1722) : 2≤a n := by
  rcases le_or_gt n 200000 with h|h
  · exact h₁.2.2 n hn h hne
  by_cases ho : n%4=0 ∨ n%4=1
  · exact easy hn ho
  have h' : n%4=2 ∨ n%4=3 := by omega
  rcases screen h hu h' with hs|ht
  · obtain ⟨p,r,hp,hp',hr,hr'⟩ := h₂ n h hu h' hs
    exact opposite hp' hr hr' (by nlinarith [Nat.pow_le_pow_left hp 2])
  exact ht

theorem tiny_kernel {n d b : ℕ} (hn : cutoff≤n) (hd : 0<d) (hd' : d≤1722)
    (he : n=d*b^2) : 2≤a n := by
  let q := step d 0
  obtain ⟨h₁,h₂,hr,hu⟩ := step_spec hd 0
  have hq : q≤6887 := by unfold q step;norm_num;omega
  have hl : 2*q^4<n :=
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hq 4)).trans_lt
      ((show 2*6887^4<cutoff by decide).trans_le hn)
  obtain ⟨⟨x,y,z⟩,hs,hy⟩ := witness (show 2≤q from le_trans (by decide) h₁) he hl hr hu
  obtain ⟨hx,hyx,_,heq⟩ := mem.mp hs
  have hm : x^2 ≡ n [MOD y] := by rw [← heq];simp
  have hnz : ¬ y ∣ x := fun h ↦ (not_le_of_gt hyx) (Nat.le_of_dvd hx h)
  change y=q ∨ y=q^2 at hy
  change q%4=3 at h₂
  rcases hy with rfl|rfl
  · exact opposite (by omega) hnz hm
      ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by decide : 2≤4))).trans hl.le)
  · have ho : q^2%4=1 := by rw [Nat.pow_mod,h₂]
    exact opposite (by omega) hnz hm (by rw [← pow_mul];exact hl.le)

theorem tail (hl : Lower) (h₁ : Prefix) (h₂ : Window) {n : ℕ}
    (hn : 1482<n) (hne : n≠1722) : 2≤a n := by
  rcases le_or_gt n cutoff with hu|hu
  · exact through h₁ h₂ hn hu hne
  obtain ⟨d,b,hs,hd,hb,he⟩ := split_off n (by omega)
  rcases le_or_gt d 1722 with ht|ht
  · exact tiny_kernel hu.le hd ht he
  rw [he]
  apply le_trans _ (scale hb)
  rcases le_or_gt d cutoff with h|h
  · exact through h₁ h₂ (by omega) h (by omega)
  by_cases ho : d%4=0 ∨ d%4=1
  · exact easy ((show 1482<cutoff by decide).trans h) ho
  exact sharp_squarefree hl h.le hs (by omega)

theorem conditional (hl : Lower) (h₁ : Prefix) (h₂ : Window) :
    type_of% @OMA.S_oeis_a393710.main := by
  refine ⟨all_growth hl,⟨h₁.2.1,?_⟩,h₁.1,?_⟩
  · intro n hn
    have := tail hl h₁ h₂ (show 1482<n by omega) (by omega)
    omega
  · intro n hn
    by_cases h : n=1722
    · rw [h,h₁.2.1]
      decide
    have := tail hl h₁ h₂ hn h
    omega
end TripleRoot

namespace TripleRoot
open Finset Real

noncomputable def fmajor (V η y : ℝ) :=
  (y-V+1/(1+η))*exp (-(1+η)*y)

noncomputable def gmajor (V η y : ℝ) :=
  (1+η)*((y-V)/η+1/η^2)*exp (-η*y)

theorem dfmajor {η : ℝ} (he : 0<η) (V y : ℝ) :
    HasDerivAt (fmajor V η) (-(1+η)*(y-V)*exp (-(1+η)*y)) y := by
  unfold fmajor
  convert! (((hasDerivAt_id' y).sub_const V).add_const (1/(1+η))).mul
    (((hasDerivAt_id' y).const_mul (-(1+η))).exp) using 1
  field_simp
  ring

theorem dgmajor {η : ℝ} (he : 0<η) (V y : ℝ) :
    HasDerivAt (gmajor V η) (-(1+η)*(y-V)*exp (-η*y)) y := by
  unfold gmajor
  convert! (((((hasDerivAt_id' y).sub_const V).div_const η).add_const (1/η^2)).const_mul
    (1+η)).mul (((hasDerivAt_id' y).const_mul (-η)).exp) using 1
  field_simp
  ring

theorem monotone_tail {M C V η x y : ℝ} (he : 0<η) (hc : 0≤C)
    (hx : V≤x) (hy : x≤y) (hm : M≤C*exp x) :
    M*fmajor V η x-C*gmajor V η x ≤ M*fmajor V η y-C*gmajor V η y := by
  let f := fun z ↦ M*fmajor V η z-C*gmajor V η z
  let f' := fun z ↦ (1+η)*(z-V)*exp (-(1+η)*z)*(C*exp z-M)
  have hd : ∀ z, HasDerivAt f (f' z) z := by
    intro z
    unfold f f'
    convert! ((dfmajor he V z).const_mul M).sub ((dgmajor he V z).const_mul C) using 1
    rw [show -η*z= -(1+η)*z+z by ring, exp_add]
    ring
  have hu : MonotoneOn f (Set.Ici x) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=f') (convex_Ici _)
      (fun y _ ↦ (hd y).continuousAt.continuousWithinAt)
      (fun z _ ↦ (hd z).hasDerivWithinAt)
    intro z hz
    have hz' : x≤z := interior_subset hz
    exact mul_nonneg (mul_nonneg
      (mul_nonneg (by linarith) (sub_nonneg.mpr (hx.trans hz'))) (exp_pos _).le)
      (sub_nonneg.mpr (hm.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hz') hc)))
  exact hu (Set.self_mem_Ici) hy hy

theorem term_bound {C M V η y : ℝ} (he : 0<η) (hc : 0≤C)
    (hy : V≤y) (hm : M≤C*exp y) :
    M*fmajor V η y≤C*gmajor V η y := by
  have hv := sub_nonneg.mpr hy
  apply (mul_le_mul_of_nonneg_right hm (by unfold fmajor;positivity)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  unfold fmajor gmajor
  rw [mul_left_comm,← exp_add,show y+ -(1+η)*y= -η*y by ring]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  field_simp
  nlinarith

theorem tail_finite {α : Type} [DecidableEq α] {C V η : ℝ} (he : 0<η) (hc : 0≤C)
    (w f : α → ℝ) (S : Finset α)
    (hw : ∀ i ∈ S, 0≤w i) (hf : ∀ i ∈ S, V≤f i)
    (hm : ∀ T ⊆ S, ∀ y : ℝ, V≤y → (∀ i ∈ T, f i ≤ y) → ∑ i ∈ T, w i ≤ C*exp y) :
    ∑ i ∈ S, w i * ((f i-V)*exp (-(1+η)*f i)) ≤ C*gmajor V η V := by
  have hh : ∀ T ⊆ S, ∀ y : ℝ, V≤y → (∀ i ∈ T, f i≤y) →
      ∑ i ∈ T, w i*fmajor V η (f i) ≤
      (∑ i ∈ T,w i)*fmajor V η y + C*(gmajor V η V-gmajor V η y) := by
    intro T
    induction T using Finset.induction_on_max_value f with
    | empty =>
      intro _ y hv _
      have h := monotone_tail (M:=0) he hc le_rfl hv (by positivity)
      simp only [sum_empty]
      linarith
    | insert a T ha hmax ih =>
      intro ht y _ hy
      have h₁ := hf a (ht (mem_insert_self _ _))
      have h₂ := ih ((subset_insert _ _).trans ht) (f a) h₁ hmax
      have h₃ : ∀ j ∈ insert a T, f j ≤ f a := by
        intro j hj
        rcases mem_insert.mp hj with rfl|hh
        · exact le_rfl
        exact hmax j hh
      have h₄ := monotone_tail he hc h₁ (hy a (mem_insert_self _ _))
        (hm _ ht (f a) h₁ h₃)
      rw [sum_insert ha] at h₄
      rw [sum_insert ha,sum_insert ha]
      linarith
  rcases S.eq_empty_or_nonempty with rfl|hn
  · simp only [sum_empty]
    unfold gmajor
    rw [sub_self]
    positivity
  obtain ⟨a,ha,hmax⟩ := S.exists_max_image f hn
  have h₁ := hh S (by rfl) (f a) (hf a ha) hmax
  have h₂ := term_bound he hc (hf a ha) (hm S (by rfl) (f a) (hf a ha) hmax)
  apply le_trans _ (show ∑ i ∈ S, w i*fmajor V η (f i) ≤ C*gmajor V η V by linarith)
  refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hw i hi)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (exp_pos _).le
end TripleRoot

namespace TripleRoot
open Finset Real

def mods (n m : ℕ) : Finset ℕ := (range m).filter fun x ↦ x^2 ≡ n [MOD m]
def R (n m : ℕ) := (mods n m).card

theorem in_mods {n m x : ℕ} :
    x ∈ mods n m ↔ x < m ∧ x^2 ≡ n [MOD m] := by simp [mods]

theorem two_roots (n : ℕ) : R n 2 = 1 := by
  have hh : mods n 2 = {n%2} := by
    ext x
    rw [in_mods,mem_singleton]
    by_cases hx : x<2
    · interval_cases x <;> unfold Nat.ModEq <;> norm_num
    · omega
  rw [R,hh,card_singleton]

theorem lift_roots (n a b : ℕ) (ha : 0<a) (hb : 0<b) (hc : a.Coprime b) :
    R n a * R n b ≤ R n (a*b) := by
  let f : ℕ × ℕ → ℕ := fun p ↦ (Nat.chineseRemainder hc p.1 p.2).val
  unfold R
  rw [← card_product]
  apply Finset.card_le_card_of_injOn f
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    refine in_mods.mpr ⟨Nat.chineseRemainder_lt_mul hc x y ha.ne' hb.ne',?_⟩
    have h₁ := ((Nat.chineseRemainder hc x y).property.1.pow 2).trans (in_mods.mp hx).2
    have h₂ := ((Nat.chineseRemainder hc x y).property.2.pow 2).trans (in_mods.mp hy).2
    exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h₁,h₂⟩
  · rintro ⟨x,y⟩ h ⟨u,v⟩ h' he
    obtain ⟨hx,hy⟩ := mem_product.mp h
    obtain ⟨hu,hv⟩ := mem_product.mp h'
    have hs := (Nat.chineseRemainder hc x y).property
    have ht := (Nat.chineseRemainder hc u v).property
    change (Nat.chineseRemainder hc x y).val=(Nat.chineseRemainder hc u v).val at he
    rw [he] at hs
    have h₁ := hs.1.symm.trans ht.1
    have h₂ := hs.2.symm.trans ht.2
    unfold Nat.ModEq at h₁ h₂
    rw [Nat.mod_eq_of_lt (in_mods.mp hx).1,Nat.mod_eq_of_lt (in_mods.mp hu).1] at h₁
    rw [Nat.mod_eq_of_lt (in_mods.mp hy).1,Nat.mod_eq_of_lt (in_mods.mp hv).1] at h₂
    exact Prod.ext h₁ h₂

def modulus (s : Finset ℕ) : ℕ := ∏ p ∈ s, p
def mass (n : ℕ) (s : Finset ℕ) : ℕ := ∏ p ∈ s, R n p

theorem mod_pos {s : Finset ℕ} (h : ∀ p ∈ s, Nat.Prime p) : 0 < modulus s :=
  prod_pos fun p hp ↦ (h p hp).pos

theorem mass_le (n : ℕ) (s : Finset ℕ) (h : ∀ p ∈ s, Nat.Prime p) :
    mass n s ≤ R n (modulus s) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [mass,prod_empty,modulus,prod_empty]
    exact Finset.card_pos.mpr ⟨0,in_mods.mpr ⟨by decide,by unfold Nat.ModEq;omega⟩⟩
  | @insert a s ha ih =>
    have hp := h a (mem_insert_self _ _)
    have hs : ∀ p ∈ s, Nat.Prime p := fun p hp ↦ h p (mem_insert_of_mem hp)
    have hc : Nat.Coprime a (modulus s) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro p hv
      exact (Nat.coprime_primes hp (hs p hv)).mpr (by rintro rfl;contradiction)
    rw [show modulus (insert a s)=a*modulus s from prod_insert ha,
      show mass n (insert a s)=R n a*mass n s from prod_insert ha]
    exact (Nat.mul_le_mul_left _ (ih hs)).trans (lift_roots n _ _ hp.pos (mod_pos hs) hc)

theorem mod_log {s : Finset ℕ} (h : ∀ p ∈ s, Nat.Prime p) :
    log (modulus s) = ∑ p ∈ s, Real.log p := by
  unfold modulus
  rw [Nat.cast_prod,Real.log_prod (fun p hp ↦ by exact_mod_cast (h p hp).ne_zero)]

theorem root_mass {n : ℕ} {S : Finset (Finset ℕ)}
    (hh : ∀ s ∈ S, ∀ p ∈ s, Nat.Prime p)
    {y : ℝ} (hy : ∀ s ∈ S, log (modulus s) ≤ y) :
    (∑ s ∈ S, (mass n s:ℝ)) ≤ (grid n (exp y)).card := by
  have hl : (∑ s ∈ S, mass n s) ≤ (S.sigma fun s ↦ mods n (modulus s)).card := by
    rw [card_sigma]
    exact sum_le_sum fun s hs ↦ mass_le n s (hh s hs)
  let f : (Σ _ : Finset ℕ, ℕ) → Point := fun z ↦ (modulus z.1,z.2)
  suffices hu : (S.sigma fun s ↦ mods n (modulus s)).card ≤ (grid n (exp y)).card by
    exact_mod_cast hl.trans hu
  apply card_le_card_of_injOn f
  · rintro ⟨s,r⟩ h
    obtain ⟨hs,hr⟩ := mem_sigma.mp h
    have hp := mod_pos (hh s hs)
    obtain ⟨hr,he⟩ := in_mods.mp hr
    have hb := Real.exp_le_exp.mpr (hy s hs)
    rw [Real.exp_log (by exact_mod_cast hp)] at hb
    refine mem_grid.mpr ⟨by exact_mod_cast hp,by simpa using hb,⟨by omega,by omega⟩,?_⟩
    simpa using Nat.modEq_iff_dvd.mp he.symm
  · rintro ⟨s,r⟩ h ⟨t,v⟩ h' he
    obtain ⟨hs,hr⟩ := mem_sigma.mp h
    obtain ⟨ht,hv⟩ := mem_sigma.mp h'
    simp only [f,Prod.mk.injEq,Nat.cast_inj] at he
    have hc := Nat.primeFactors_prod (hh s hs)
    change (modulus s).primeFactors=s at hc
    rw [he.1,modulus,Nat.primeFactors_prod (hh t ht)] at hc
    rw [hc,he.2]
end TripleRoot

namespace TripleRoot
open Finset Real

theorem product_log (w f : ℕ → ℝ) (hw : ∀ i, 0≤w i) (E : Finset ℕ) :
    (∑ s ∈ E.powerset, (∏ p ∈ s, w p)*(∑ p ∈ s, f p)) =
    (∏ p ∈ E, (1+w p)) * (∑ p ∈ E, (w p*f p)/(1+w p)) := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert a E ha ih =>
    rw [sum_powerset_insert ha,prod_insert ha,sum_insert ha]
    have ht : (∑ s ∈ E.powerset, (∏ p ∈ insert a s,w p)*(∑ p ∈ insert a s,f p)) =
        w a*f a * (∑ s ∈ E.powerset, ∏ p ∈ s,w p) +
        w a * (∑ s ∈ E.powerset, (∏ p ∈ s, w p)*(∑ p ∈ s, f p)) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro s hs
      have h : a ∉ s := fun h ↦ ha (mem_powerset.mp hs h)
      rw [sum_insert h,prod_insert h]
      ring
    rw [ht,ih,← prod_one_add]
    have hp : 0<1+w a := by linarith [hw a]
    field_simp
    ring

noncomputable def wp (n : ℕ) (η : ℝ) (p : ℕ) :=
  (R n p:ℝ)*exp (-(1+η)*log p)

noncomputable def wt (n : ℕ) (V η : ℝ) (s : Finset ℕ) :=
  (mass n s:ℝ)*((log (modulus s)-V)*exp (-(1+η)*log (modulus s)))

theorem expansion {n : ℕ} {η V : ℝ} (E : Finset ℕ) (hh : ∀ p ∈ E, Nat.Prime p)
    (hs : V < ∑ p ∈ E, (wp n η p*log p)/(1+wp n η p)) :
    0 < ∑ s ∈ E.powerset, wt n V η s := by
  let w := wp n η
  have hw : ∀ p, 0≤w p := by intro p;unfold w wp;positivity
  have ht : ∀ s ∈ E.powerset, wt n V η s =
      ((∏ p ∈ s,w p)*(∑ p ∈ s,log p)) - V*(∏ p ∈ s,w p) := by
    intro s h
    have h' : ∀ p ∈ s, Nat.Prime p := fun p hp ↦ hh p (mem_powerset.mp h hp)
    unfold wt w wp mass
    rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, mod_log h',Nat.cast_prod]
    ring
  rw [sum_congr rfl ht,sum_sub_distrib,← mul_sum,
    product_log w (fun p ↦ log p) hw,← prod_one_add,mul_comm V,← mul_sub]
  exact mul_pos (prod_pos (fun p _ ↦ by linarith [hw p])) (sub_pos.mpr hs)

theorem positive_sum {n : ℕ} {η V : ℝ} (E : Finset ℕ) (he : 2 ∈ E)
    (hv : 1≤V) (hh : 0 < ∑ s ∈ E.powerset, wt n V η s) :
    V+(V-log 2)*exp (-(1+η)*log 2) <
    ∑ s ∈ E.powerset with V≤log (modulus s), wt n V η s := by
  let T := E.powerset.filter (fun s ↦ ¬V≤log (modulus s))
  have hlog : log 2<1 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ)<2)).mpr
    linarith [Real.exp_one_gt_d9]
  have hsub : ({∅,{2}} : Finset (Finset ℕ)) ⊆ T := by
    intro s hs
    rcases mem_insert.mp hs with rfl|hs
    · simp [T,modulus];linarith
    rw [mem_singleton.mp hs]
    simp [T,modulus,he]
    linarith
  have hst : (∑ s ∈ T, wt n V η s) ≤ ∑ s ∈ ({∅,{2}}:Finset (Finset ℕ)),wt n V η s := by
    rw [← neg_le_neg_iff,← sum_neg_distrib,← sum_neg_distrib]
    apply sum_le_sum_of_subset_of_nonneg hsub
    intro s hs _
    apply neg_nonneg.mpr
    unfold wt
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge (mem_filter.mp hs).2))
        (exp_pos _).le)
  rw [sum_insert (by simp),sum_singleton] at hst
  have h₀ : wt n V η ∅ = -V := by simp [wt,modulus,mass]
  have h₂ : wt n V η {2}=(log 2-V)*exp (-(1+η)*log 2) := by
    simp [wt,modulus,mass,two_roots]
  rw [h₀,h₂] at hst
  rw [← sum_filter_add_sum_filter_not _ (fun s ↦ V≤log (modulus s))] at hh
  unfold T at hst
  linarith
end TripleRoot

namespace TripleRoot
open Finset Real

def PrimeInput : Prop := ∀ n : ℕ, cutoff≤n → Squarefree n →
  let t := log (4*(n:ℝ))
  let η := 1/(4*t)
  ∃ E : Finset ℕ, 2 ∈ E ∧ (∀ p ∈ E, Nat.Prime p) ∧
    9*t/4 < ∑ p ∈ E, (wp n η p * log p)/(1+wp n η p)

theorem no_square {n : ℕ} (hn : 1<n) (hs : Squarefree n) (u k : ℤ) (hk : 0<k) :
    u^2 ≠ (n:ℤ)*k^2 := by
  intro he
  have he' : (u:ℚ)^2=(n:ℚ)*(k:ℚ)^2 := by exact_mod_cast he
  have hk' : 0<(k:ℚ) := by exact_mod_cast hk
  have hh : IsSquare (n:ℚ) := by
    refine ⟨(u:ℚ)/k,?_⟩
    rw [←sq,div_pow,he']
    field_simp
  obtain ⟨m,hm⟩ := Rat.isSquare_natCast_iff.mp hh
  rw [← sq] at hm
  have hne : m≠1 := by intro hx;rw [hx] at hm;norm_num at hm;omega
  rw [hm] at hs
  exact absurd ((Nat.squarefree_pow_iff hne (by decide : 2≠0)).mp hs).2 (by decide)

theorem log_root {n : ℕ} (hn : cutoff≤n) :
    38<log (4*(n:ℝ)) ∧ 9+(3:ℝ)/2*log (√(n:ℝ)) ≤ log (4*(n:ℝ)) := by
  obtain ⟨u,hu,he⟩ := power_scale hn
  have ht := (logbounds hn hu he).1
  have hp : 0<n := lt_of_lt_of_le (by decide : 0<cutoff) hn
  have hh : log (n:ℝ) ≤ log (4*(n:ℝ)) :=
    Real.log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  rw [Real.log_sqrt (by positivity)]
  exact ⟨ht,by linarith⟩

theorem numerical {t C : ℝ} (ht : 38<t) (hc : 0≤C)
    (h : let V := 9*t/4; let η := 1/(4*t)
      V+(V-log 2)*exp (-(1+η)*log 2)< C*gmajor V η V) :
    1<4*t*C := by
  let V := 9*t/4
  let η := 1/(4*t)
  have ht' : 0<t := by linarith
  have hη : 0<η := by unfold η; positivity
  have hη' : 1+η≤101/100 := by
    have hh : η≤1/100 := by unfold η;rw [div_le_iff₀ (by positivity)];linarith
    linarith
  have he : 0<log 2 := log_pos (by norm_num)
  have h₂ : log 2<1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [Real.exp_one_gt_d9])
  have hv : 1<V := by unfold V;linarith
  have hw : 1/4 ≤ exp (-(1+η)*log 2) := by
    have hh : exp (-(2:ℝ)*log 2)=1/4 := by
      rw [neg_mul,exp_neg,two_mul,exp_add,exp_log (by norm_num)]
      norm_num
    rw [← hh]
    exact exp_le_exp.mpr (by nlinarith)
  have hu : 8*t/3 < V+(V-log 2)*exp (-(1+η)*log 2) := by
    have := mul_le_mul_of_nonneg_left hw (show 0≤V-log 2 by linarith)
    unfold V at *
    linarith
  by_contra! hsmall
  have hx : exp (-η*V) ≤ 16/25 := by
    have hz : η*V=9/16 := by unfold η V;field_simp;ring
    rw [neg_mul,hz,exp_neg]
    apply (inv_le_comm₀ (by positivity) (by norm_num)).mpr
    linarith [Real.add_one_le_exp (9/16)]
  have hf : C*gmajor V η V ≤ 8*t/3 := by
    have h1 : C*(1+η)*exp (-η*V) ≤ C*(101/100)*(16/25) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hη' hc) hx (exp_pos _).le (by positivity)
    have hu' := mul_le_mul_of_nonneg_right h1 (show 0≤(4*t)^2 by positivity)
    have hz : C*gmajor V η V = C*(1+η)*exp (-η*V)*(4*t)^2 := by
      unfold gmajor η
      rw [sub_self,zero_div,zero_add]
      field_simp
    rw [hz]
    apply hu'.trans
    linarith [mul_le_mul_of_nonneg_right hsmall ht'.le]
  exact (not_lt_of_ge hf) (hu.trans h)

theorem lower_of_prime (h : PrimeInput) : Lower := by
  intro n hn hs
  let B := √(n:ℝ)
  let t := log (4*(n:ℝ))
  let V := 9*t/4
  let η := 1/(4*t)
  have hn' : 1<n := lt_of_lt_of_le (by decide : 1<cutoff) hn
  have hb : 0<B := by unfold B;positivity
  have hb' : B^2=((n:ℤ):ℝ) := by simp [B]
  have ht : 38<t := (log_root hn).1
  have ht' : 0<t := by linarith
  have hη : 0<η := by unfold η;positivity
  have hv : 1≤V := by unfold V;linarith
  obtain ⟨E,he,hep,h₁⟩ := h n hn hs
  have h₂ := positive_sum E he hv (expansion (η:=η) (V:=V) E hep h₁)
  let S := E.powerset.filter (fun s ↦ V≤log (modulus s))
  let C := (height n:ℝ)*t/B
  have hc : 0≤C := by unfold C;positivity
  have h₃ : ∀ T ⊆ S, ∀ y : ℝ, V≤y → (∀ i ∈ T, log (modulus i)≤y) →
      ∑ i ∈ T, (mass n i:ℝ) ≤ C*exp y := by
    intro T hT y hy hx
    have hl : ∀ s ∈ T, ∀ p ∈ s, Nat.Prime p := by
      intro s hs p hp
      exact hep p (mem_powerset.mp (mem_filter.mp (hT hs)).1 hp)
    have hg : B ≤ exp y := by
      apply (Real.log_le_iff_le_exp hb).mp
      have := (log_root hn).2
      change 9+(3:ℝ)/2*log B ≤ t at this
      unfold V at hy
      linarith
    apply (root_mass (n:=n) hl hx).trans
    apply (root_mean hb hb' (no_square hn' hs) hg (log_root hn).2).trans
    unfold C t height B
    exact le_of_eq (by ring)
  have h₄ := tail_finite hη hc (fun i ↦ (mass n i:ℝ)) (fun i ↦ log (modulus i)) S
    (by intros;positivity) (fun i hi ↦ (mem_filter.mp hi).2) h₃
  have h₅ := numerical (C:=C) ht hc (h₂.trans_le h₄)
  unfold C at h₅
  rw [← mul_div_assoc,lt_div_iff₀ hb,one_mul] at h₅
  change B < (height n:ℝ)*(4*t^2)
  linarith

theorem conditional_prime (h : PrimeInput) (h₁ : Prefix) (h₂ : Window) :
    type_of% @OMA.S_oeis_a393710.main := conditional (lower_of_prime h) h₁ h₂
end TripleRoot

namespace TripleRoot
open Finset Real

noncomputable def aux (a b η x : ℝ) :=
  (a*x-b+a/η)*exp (-η*x)

theorem below_step {a b η x y M : ℝ} (ha : 0≤a) (he : 0<η) (hxy : x≤y)
    (hM : a*y-b≤M) :
    aux a b η x - aux a b η y ≤ M*(exp (-η*x)-exp (-η*y)) := by
  have h : exp (-η*y) ≤ exp (-η*x) := exp_le_exp.mpr (by nlinarith)
  have hh : exp (-η*x)*(1-η*(y-x)) ≤ exp (-η*y) := by
    rw [show -η*y = -η*x+ -(η*(y-x)) by ring,exp_add]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    linarith [add_one_le_exp (-(η*(y-x)))]
  have h₁ := mul_le_mul_of_nonneg_left hh ha
  apply le_trans _ (mul_le_mul_of_nonneg_right hM (sub_nonneg.mpr h))
  unfold aux
  generalize exp (-η*x) = u at *
  generalize exp (-η*y) = v at *
  field_simp
  linarith

theorem below_aux {α : Type} [DecidableEq α] {a b η X : ℝ} (ha : 0<a) (he : 0<η)
    (w f : α → ℝ) (hw : ∀ i, 0≤w i) (E : Finset α)
    {Y : ℝ} (hy : X≤Y) (hY : ∀ p ∈ E, f p≤Y)
    (hp : ∀ y : ℝ, X≤y → y≤Y → a*y-b ≤ ∑ p ∈ E with f p<y, w p) :
    aux a b η X - aux a b η Y + (∑ p ∈ E, w p)*exp (-η*Y) ≤
    ∑ p ∈ E, w p*exp (-η*f p) := by
  induction E using Finset.induction_on_max_value f generalizing Y with
  | empty =>
    have hh := hp Y hy le_rfl
    simp only [filter_empty,sum_empty] at hh
    simp only [sum_empty]
    linarith [below_step ha.le he hy hh]
  | insert i E hi hmax ih =>
    have hY' := hY i (mem_insert_self _ _)
    have h₁ : a*Y-b ≤ ∑ p ∈ insert i E,w p :=
      (hp Y hy le_rfl).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun p _ _ ↦ hw p))
    rcases le_total X (f i) with h|h
    · have h₂ : ∀ y : ℝ, X≤y → y≤f i → a*y-b ≤ ∑ p ∈ E with f p<y, w p := by
        intro y hxy hyi
        simpa [filter_insert,not_lt.mpr hyi] using hp y hxy (hyi.trans hY')
      have h₃ := below_step ha.le he hY' h₁
      have h₄ := ih h hmax h₂
      rw [sum_insert hi] at h₃
      rw [sum_insert hi,sum_insert hi]
      linarith
    · have h₂ : (∑ p ∈ insert i E,w p)*exp (-η*X) ≤
          ∑ p ∈ insert i E, w p*exp (-η*f p) := by
        rw [sum_mul]
        apply sum_le_sum
        intro p hp
        have hu : f p≤X := by
          rcases mem_insert.mp hp with rfl|hp
          · exact h
          exact (hmax p hp).trans h
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (hw p)
      linarith [below_step ha.le he hy h₁]

theorem below {α : Type} [DecidableEq α] {a b η X Y : ℝ} (ha : 0<a) (he : 0<η)
    (w f : α → ℝ) (hw : ∀ i, 0≤w i) (E : Finset α)
    (hx : a*X=b) (hy : X≤Y) (hY : ∀ p ∈ E, f p≤Y)
    (hp : ∀ y : ℝ, X≤y → y≤Y → a*y-b ≤ ∑ p ∈ E with f p<y, w p) :
    (a/η)*(exp (-η*X)-exp (-η*Y)) ≤ ∑ p ∈ E, w p*exp (-η*f p) := by
  have h₁ : a*Y-b ≤ ∑ p ∈ E, w p :=
    (hp Y hy le_rfl).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun p _ _ ↦ hw p))
  apply le_trans _ (below_aux ha he w f hw E hy hY hp)
  unfold aux
  rw [hx]
  linarith [mul_le_mul_of_nonneg_right h₁ (exp_pos (-η*Y)).le]

theorem below_numerical {t : ℝ} (ht : 38<t) :
    let η := 1/(4*t)
    9*t/4 < ((63/64)/η)*(exp (-η*(16*t/9))-exp (-η*(32*t))) := by
  have ht' : 0<t := by linarith
  dsimp only
  rw [show -(1/(4*t))*(16*t/9)= -(2:ℝ)/9 + -(2:ℝ)/9 by field_simp;ring,
      show -(1/(4*t))*(32*t)= -(8:ℝ) by field_simp;ring,exp_add,exp_neg (8:ℝ)]
  have he : (256:ℝ)≤exp 8 := by
    rw [show (8:ℝ)=(↑(8:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
    exact (show (256:ℝ)=2^8 by norm_num).le.trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 8)
  have hi : (exp 8)⁻¹≤1/256 := by rw [← one_div];exact one_div_le_one_div_of_le (by norm_num) he
  have hh := add_one_le_exp (-(2:ℝ)/9)
  rw [show (63/64)/(1/(4*t))=63/16*t by field_simp;ring]
  have hb : (49:ℝ)/81-1/256 ≤
      exp (-(2:ℝ)/9)*exp (-(2:ℝ)/9)-(exp 8)⁻¹ := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hb ht'.le]
end TripleRoot

namespace TripleRoot
open Finset Real

noncomputable def ps (X : ℝ) := (Icc 2 ⌊X⌋₊).filter Nat.Prime

theorem in_ps {X : ℝ} (hx : 0≤X) {p : ℕ} :
    p ∈ ps X ↔ p.Prime ∧ (p:ℝ)≤X := by
  simp only [ps,mem_filter,mem_Icc]
  exact ⟨fun h ↦ ⟨h.2,(Nat.cast_le.mpr h.1.2).trans (Nat.floor_le hx)⟩,
    fun h ↦ ⟨⟨h.1.two_le,Nat.le_floor h.2⟩,h.1⟩⟩

theorem two_max (n : ℕ) {p : ℕ} (hp : p.Prime) : R n p ≤ 2 := by
  unfold R
  rcases (mods n p).eq_empty_or_nonempty with he|hh
  · simp [he]
  obtain ⟨x,hx⟩ := hh
  obtain ⟨hx,hxe⟩ := in_mods.mp hx
  have hs : mods n p ⊆ {x,p-x} := by
    intro y hy
    obtain ⟨hy,hye⟩ := in_mods.mp hy
    have hd := Nat.modEq_iff_dvd.mp (hxe.trans hye.symm)
    rw [Nat.cast_pow,Nat.cast_pow,sq_sub_sq,mul_comm] at hd
    have hi : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    simp only [mem_insert,mem_singleton]
    rcases hi.dvd_or_dvd hd with h|h
    · have hu := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)
      omega
    · obtain ⟨k,hk⟩ := h
      rcases lt_trichotomy k 1 with ht|rfl|ht
      · have h₁ := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg p) (by omega : k≤0)
        omega
      · omega
      · have h₁ := mul_le_mul_of_nonneg_left (by omega : 2≤k) (Int.natCast_nonneg p)
        omega
  apply (card_le_card hs).trans
  simpa using (Finset.card_insert_le x ({p-x}:Finset ℕ))

theorem telescoping {x : ℝ} (hx : 1≤x) :
    4*log (x+1)/(x+1)^2 ≤ 8*(1/√x-1/√(x+1)) := by
  have hp : 0<x := by linarith
  have hl := log_le_sub_one_of_pos (show 0<√(x+1)/2 by positivity)
  rw [log_div (by positivity) (by norm_num),log_sqrt (by positivity)] at hl
  have h₂ : log 2<1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    (by linarith [Real.exp_one_gt_d9])
  have hh : log (x+1)≤√(x+1) := by linarith
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤4))
    (sq_nonneg (x+1))).trans
  let u := √x
  let v := √(x+1)
  have hu : 0<u := by unfold u;positivity
  have hv : 0<v := by unfold v;positivity
  have ht : u≤v := Real.sqrt_le_sqrt (by linarith)
  have he : v^2=x+1 := Real.sq_sqrt (by positivity)
  have he' : u^2=x := Real.sq_sqrt hp.le
  have hw : 1/u-1/v=1/(u*v*(u+v)) := by
    field_simp
    nlinarith
  change 4*v/(x+1)^2 ≤ 8*(1/u-1/v)
  rw [hw,← he]
  field_simp
  nlinarith

theorem sum_loss (N : ℕ) :
    ∑ p ∈ Icc 2 N, 4*log (p:ℝ)/(p:ℝ)^2 ≤ 8 := by
  by_cases h : N=0
  · simp [h]
  suffices hu : ∑ p ∈ Icc 2 N,4*log (p:ℝ)/(p:ℝ)^2 ≤ 8*(1-1/√(N:ℝ)) by
    exact hu.trans (by linarith [show 0≤1/√(N:ℝ) by positivity])
  induction N with
  | zero => contradiction
  | succ N ih =>
    rcases eq_or_ne N 0 with rfl|hN
    · simp
    have hh := ih hN
    rw [sum_Icc_succ_top (by omega)]
    push_cast
    linarith [telescoping (x:=(N:ℝ)) (by exact_mod_cast (show 1≤N by omega))]

end TripleRoot

namespace TripleRoot
open Finset Real

noncomputable def base (n p : ℕ) := (R n p:ℝ)*log p/p

def Profile : Prop := ∀ n : ℕ, cutoff≤n → Squarefree n →
    ∀ x : ℝ, 1≤x →
      (63:ℝ)/64*log x-3/2*log (4*(n:ℝ)) ≤ ∑ p ∈ ps x, base n p

noncomputable def score (n : ℕ) (η : ℝ) (p : ℕ) :=
  base n p/(1+wp n η p)

theorem score_nonneg (n : ℕ) (η : ℝ) (p : ℕ) : 0 ≤ score n η p := by
  by_cases h : p=0
  · simp [score,base,h]
  have hp : 1≤(p:ℝ) := by exact_mod_cast (show 1≤p by omega)
  have hh := log_nonneg hp
  unfold score base wp
  positivity

theorem penalty {n p : ℕ} (hp : p.Prime) {η : ℝ} (he : 0<η) :
    base n p ≤ score n η p + 4*log p / (p:ℝ)^2 := by
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have hh : 0≤log (p:ℝ) := log_nonneg (by exact_mod_cast (show 1≤p from hp.pos))
  have h2 : (R n p:ℝ)≤2 := by exact_mod_cast two_max n hp
  have hn : 0 ≤ (R n p:ℝ) := by positivity
  have hw : wp n η p≤2/(p:ℝ) := by
    have hq : exp (-(1+η)*log p) ≤ exp (-log p) := exp_le_exp.mpr (by nlinarith)
    rw [exp_neg,exp_log hp'] at hq
    unfold wp
    rw [div_eq_mul_inv]
    exact mul_le_mul h2 hq (exp_pos _).le (by norm_num)
  have hb : 0≤wp n η p := by unfold wp;positivity
  have hl : 0≤base n p := by unfold base; positivity
  have h₁ : base n p≤2*log p/(p:ℝ) := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hh) hp'.le
  have h₃ : base n p * wp n η p ≤ 4*log p/(p:ℝ)^2 := by
    apply (mul_le_mul h₁ hw hb (hl.trans h₁)).trans
    exact le_of_eq (by ring)
  unfold score
  have h₄ : base n p/(1+wp n η p) ≤ base n p := by
    apply div_le_self hl
    linarith
  apply (sub_le_iff_le_add'.mp ?_)
  rw [show base n p-base n p/(1+wp n η p) = (base n p/(1+wp n η p))*wp n η p by
    field_simp;ring]
  exact (mul_le_mul_of_nonneg_right h₄ hb).trans h₃

theorem profile_score (h : Profile) {n : ℕ} (hn : cutoff≤n) (hs : Squarefree n)
    {η : ℝ} (he : 0<η) {x : ℝ} (hx : 1≤x) :
    (63:ℝ)/64*log x-3/2*log (4*(n:ℝ))-8 ≤ ∑ p ∈ ps x, score n η p := by
  have hh := h n hn hs x hx
  have hi : ∑ p ∈ ps x, 4*log (p:ℝ)/(p:ℝ)^2 ≤ 8 := by
    apply le_trans _ (sum_loss ⌊x⌋₊)
    apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
    intro p hp _
    have ht : 1≤(p:ℝ) := by
      exact_mod_cast ((show 1≤2 by decide).trans (mem_Icc.mp hp).1)
    have := log_nonneg ht
    positivity
  have hb := sum_le_sum (s:=ps x) (fun p hp ↦ penalty (n:=n) (mem_filter.mp hp).2 he)
  rw [sum_add_distrib] at hb
  linarith

theorem profile_prime (h : Profile) : PrimeInput := by
  intro n hn hs
  let t := log (4*(n:ℝ))
  let η := 1/(4*t)
  have ht : 38<t := (log_root hn).1
  have ht' : 0<t := by linarith
  have hp : 0<η := by unfold η;positivity
  let E := ps (exp (32*t))
  have hh (p : ℕ) : p ∈ E ↔ p.Prime ∧ log p≤32*t := by
    rw [show E=ps (exp (32*t)) from rfl,in_ps (exp_pos _).le]
    exact and_congr_right fun h ↦ (Real.log_le_iff_le_exp (by exact_mod_cast h.pos)).symm
  have he : 2 ∈ E := by
    rw [hh]
    have h₂ : log 2<1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr
      (by linarith [Real.exp_one_gt_d9])
    exact ⟨by decide,by norm_num;linarith⟩
  have hf : ∀ p ∈ E, p.Prime := fun p h ↦ ((hh p).mp h).1
  refine ⟨E,he,hf,?_⟩
  have hu : ∀ y : ℝ, 16*t/9 ≤ y → y ≤ 32*t →
      63/64*y-7*t/4 ≤ ∑ p ∈ E.filter (fun p : ℕ ↦ log p < y), score n η p := by
    intro y hy hy'
    let x := exp (y-1)
    have hx : 1≤x := Real.one_le_exp (by linarith)
    have hsub : ps x ⊆ E.filter (fun p : ℕ ↦ log p<y) := by
      intro p h
      obtain ⟨h₁,h₂⟩ := (in_ps (by linarith : 0≤x)).mp h
      have h₃ := (Real.log_le_iff_le_exp (by exact_mod_cast h₁.pos : (0:ℝ)<p)).mpr h₂
      exact mem_filter.mpr ⟨(hh p).mpr ⟨h₁,by linarith⟩,by linarith⟩
    have hh' := profile_score h hn hs hp hx
    rw [show log x=y-1 from Real.log_exp _] at hh'
    change 63/64*(y-1)-3/2*t-8≤_ at hh'
    exact le_trans (by linarith) (sum_le_sum_of_subset_of_nonneg
      hsub (fun p _ _ ↦ score_nonneg n η p))
  have hmain := below (a:=63/64) (b:=7*t/4) (X:=16*t/9) (Y:=32*t)
    (by norm_num) hp (score n η) (fun p : ℕ ↦ log p) (score_nonneg n η) E
    (by ring) (by linarith) (fun p h ↦ ((hh p).mp h).2) hu
  apply (below_numerical ht).trans_le
  apply hmain.trans
  apply le_of_eq
  apply sum_congr rfl
  intro p h
  have hp' : 0<(p:ℝ) := by exact_mod_cast (hf p h).pos
  have hw : exp (-(1+η)*log p)= (p:ℝ)⁻¹*exp (-η*log p) := by
    rw [show -(1+η)*log p= -log p+-η*log p by ring,exp_add,exp_neg,exp_log hp']
  change score n η p*exp (-η*log p)=wp n η p*log p/(1+wp n η p)
  unfold score base wp
  rw [hw]
  ring

theorem conditional_profile (h : Profile) (h₁ : Prefix) (h₂ : Window) :
    type_of% @OMA.S_oeis_a393710.main := conditional_prime (profile_prime h) h₁ h₂
end TripleRoot
namespace TripleRoot
open Polynomial Finset

section Jets
variable {K : Type} [CommRing K]

def jet (z w : K) (r s j : ℕ) := (r.descFactorial j : K)*z^(r-j)*w^s

def interp {L : ℕ} (S : ℕ) (z w : Fin L → K) : Matrix (Fin L × Fin S) (Fin L × Fin S) K :=
  Matrix.of fun i j ↦ jet (z j.1) (w j.1) i.1.val i.2.val j.2.val

theorem map_interp {E : Type} [CommRing E] {L : ℕ} (S : ℕ) (z w : Fin L → K) (f : K →+* E) :
    f (interp S z w).det = (interp S (f ∘ z) (f ∘ w)).det := by
  rw [RingHom.map_det]
  congr 1
  ext
  simp [interp,jet]

theorem iter_frozen (P Q : K[X]) (h : derivative Q=0) (j : ℕ) :
    (derivative^[j]) (P*Q) = (derivative^[j]) P * Q := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,derivative_mul,h,Function.iterate_succ_apply']
    simp

theorem jet_eval {L : ℕ} [CharP K L] (z c : K) (r s j : ℕ) :
    eval z ((derivative^[j]) (C c * X^(r+L*s))) = c * jet z (z^L) r s j := by
  have hh : derivative (X^(L*s) : K[X]) = 0 := by simp [derivative_X_pow]
  rw [iterate_derivative_C_mul,pow_add,iter_frozen _ _ hh,iterate_derivative_X_pow_eq_C_mul]
  simp [jet,pow_mul]

end Jets

section HermiteField
variable {K : Type} [Field K] {L S : ℕ} [CharP K L]

theorem vanishing_mult (hL : L.Prime) (hS : S≤L) (z : K) (P : K[X])
    (h : ∀ j<S, eval z ((derivative^[j]) P)=0) : (X-C z)^S ∣ P := by
  have hh : X^S ∣ taylor z P := by
    rw [X_pow_dvd_iff]
    intro j hj
    rw [taylor_coeff]
    have hf : (j.factorial : K)≠0 := fun e ↦
      (not_le_of_gt (hj.trans_le hS)) (hL.dvd_factorial.mp ((CharP.cast_eq_zero_iff K L _).mp e))
    have hv := h j hj
    rw [← factorial_smul_hasseDeriv,LinearMap.smul_apply,eval_smul,nsmul_eq_mul] at hv
    exact (mul_eq_zero.mp hv).resolve_left hf
  obtain ⟨Q,hQ⟩ := hh
  refine ⟨taylor (-z) Q,?_⟩
  have he := congrArg (taylor (-z)) hQ
  simpa only [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_X_pow,map_neg,
    sub_eq_add_neg] using he

theorem hermite_zero (hL : L.Prime) (hS : S≤L) (z : Fin L → K)
    (hz : Function.Injective z) (P : K[X]) (hd : P.natDegree<L*S)
    (h : ∀ i, ∀ j<S, eval (z i) ((derivative^[j]) P)=0) : P=0 := by
  let f (i : Fin L) := (X-C (z i))^S
  have hv : ∏ i, f i ∣ P := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero_of_ne (hz.ne hij)).isUnit).pow
    exact fun i _ ↦ vanishing_mult hL hS (z i) P (h i)
  by_contra hp
  have ht := natDegree_le_of_dvd hv hp
  rw [natDegree_prod_of_monic _ _ (fun i _ ↦ (monic_X_sub_C (z i)).pow S)] at ht
  simp at ht
  omega

theorem distinct_exps (i k : Fin L × Fin S)
    (h : i.1.val+L*i.2.val=k.1.val+L*k.2.val) : i=k := by
  have h₀ := congrArg (·%L) h
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.1.isLt,
    Nat.mod_eq_of_lt k.1.isLt] at h₀
  rw [h₀] at h
  exact Prod.ext (Fin.ext h₀) (Fin.ext (Nat.eq_of_mul_eq_mul_left
    (Nat.zero_lt_of_lt i.1.isLt) (Nat.add_left_cancel h)))

theorem interp_nonzero (hL : L.Prime) (hS : S≤L) (hS' : 0<S) (z w : Fin L → K)
    (hz : Function.Injective z) (hw : ∀ i, w i=(z i)^L) : (interp S z w).det≠0 := by
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit,Fintype.linearIndependent_iff]
  intro c hc
  let e (i : Fin L × Fin S) := i.1.val+L*i.2.val
  let P : K[X] := ∑ i : Fin L × Fin S, C (c i)*X^(e i)
  have hd : P.natDegree<L*S := by
    have hl := Nat.mul_pos hL.pos hS'
    suffices P.natDegree ≤ L*S-1 by omega
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_X_pow]
    have hi := Nat.mul_le_mul_left L i.2.isLt
    rw [Nat.mul_succ] at hi
    unfold e
    omega
  have hv : P=0 := by
    apply hermite_zero hL hS z hz P hd
    intro i j hj
    have hs := congrFun hc (i,⟨j,hj⟩)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
      Matrix.row_def,interp,Matrix.of_apply,hw] at hs
    unfold P e
    rw [iterate_derivative_sum,eval_finsetSum]
    simpa only [jet_eval] using hs
  intro i
  have hh := congrArg (fun Q : K[X] ↦ Q.coeff (e i)) hv
  simp only [P,finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero] at hh
  rw [Finset.sum_eq_single i] at hh
  · simpa using hh
  · intro j _ hne
    exact if_neg (fun he ↦ hne (distinct_exps i j he).symm)
  · simp

end HermiteField
end TripleRoot

namespace TripleRoot
open Polynomial Finset

section Changing
variable {K I : Type} [CommRing K] [DecidableEq I] [Fintype I]

theorem change_aux (A : Matrix I I K) (f : I → ℕ) (s : Finset I) (B : Matrix I I K)
    (ha : ∀ i ∉ s, B i = A i)
    (hh : ∀ i ∈ s, B i = A i ∨ ∃ j, f j < f i ∧ B i = A i - A j) : B.det=A.det := by
  induction s using Finset.strongInductionOn generalizing B with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi,hm⟩ := Finset.exists_min_image s f hs
      let D := B.updateRow i (A i)
      have he : D.det=A.det := by
        apply ih (s.erase i) (Finset.erase_ssubset hi)
        · intro j hj
          by_cases hji : j=i
          · simp [D,hji]
          rw [show D j=B j from Matrix.updateRow_ne hji]
          exact ha j (fun e ↦ hj (Finset.mem_erase.mpr ⟨hji,e⟩))
        intro j hj
        obtain ⟨hji,hj'⟩ := Finset.mem_erase.mp hj
        rw [show D j=B j from Matrix.updateRow_ne hji]
        exact hh j hj'
      rw [← he]
      rcases hh i hi with h|⟨j,hf,h⟩
      · simp [D,← h]
      have hji : j≠i := fun e ↦ (ne_of_lt hf) (congrArg f e)
      have hj : j∉s := fun hj ↦ (not_le_of_gt hf) (hm j hj)
      have hD : D j=A j := (Matrix.updateRow_ne hji).trans (ha j hj)
      have h' := Matrix.det_updateRow_add_smul_self D hji.symm (-1:K)
      rw [hD,show D i=A i by simp [D],neg_one_smul,← sub_eq_add_neg,← h] at h'
      simpa [D] using h'
    have he : B=A := by
      ext i j
      rw [ha i (fun e ↦ hs ⟨i,e⟩)]
    rw [he]

theorem change_det (A B : Matrix I I K) (f : I → ℕ)
    (h : ∀ i, B i = A i ∨ ∃ j, f j < f i ∧ B i = A i - A j) : B.det=A.det :=
  change_aux A f univ B (by simp) (fun i _ ↦ h i)

theorem row_factor (A : Matrix I I K) (x : K) (h : I → ℕ)
    (hv : ∀ i j, x^(h i) ∣ A i j) : x^(∑ i, h i) ∣ A.det := by
  choose g hg using hv
  let D := Matrix.of g
  have he : A=Matrix.of fun i j ↦ x^(h i)*D i j := by ext i j;exact hg i j
  rw [he,Matrix.det_mul_column,← Finset.prod_pow_eq_pow_sum]
  exact dvd_mul_right _ _
end Changing

section LocalOrder
variable {K : Type} [CommRing K]

def jetDvd (z x : K) (P : K[X]) := ∀ j : ℕ, x ∣ eval z ((derivative^[j]) P)

theorem jetDvd_mul {P Q : K[X]} {z x y : K} (h : jetDvd z x P) (h' : jetDvd z y Q) :
    jetDvd z (x*y) (P*Q) := by
  intro j
  rw [iterate_derivative_mul,eval_finsetSum]
  apply Finset.dvd_sum
  intro k _
  rw [eval_smul,nsmul_eq_mul,eval_mul]
  exact dvd_mul_of_dvd_right (mul_dvd_mul (h _) (h' _)) _

theorem jetDvd_pow {P : K[X]} {z x : K} (h : jetDvd z x P) (m : ℕ) :
    jetDvd z (x^m) (P^m) := by
  induction m with
  | zero => intro i;rw [pow_zero];exact one_dvd _
  | succ m ih =>
    rw [pow_succ,pow_succ]
    exact jetDvd_mul ih h

theorem jetDvd_base {p : ℕ} {z w : K} (hp : (p:K) ∣ z^p-w) :
    jetDvd z (p:K) (X^p-C w) := by
  rintro (_|j)
  · simpa using hp
  rw [Function.iterate_succ_apply,map_sub,derivative_C,sub_zero,derivative_X_pow,
    iterate_derivative_C_mul,eval_mul,eval_C]
  exact dvd_mul_right _ _

noncomputable def layer (p h r s : ℕ) (w : K) :=
  (C (w^s) * X^(r-p*h)) * (X^p-C w)^h

theorem jetDvd_layer {p : ℕ} {z w : K} (hp : (p:K) ∣ z^p-w) (h r s : ℕ) :
    jetDvd z ((p:K)^h) (layer p h r s w) := by
  have hh : jetDvd z 1 (C (w^s) * X^(r-p*h)) := fun _ ↦ one_dvd _
  simpa [layer] using jetDvd_mul hh (jetDvd_pow (jetDvd_base hp) h)

theorem layer_zero (p r s j : ℕ) (z w : K) :
    eval z ((derivative^[j]) (layer p 0 r s w)) = jet z w r s j := by
  simp only [layer,jet,mul_zero, Nat.sub_zero,pow_zero,mul_one,iterate_derivative_C_mul,iterate_derivative_X_pow_eq_C_mul,eval_mul,eval_C,eval_pow,eval_X]
  ring

theorem layer_next {p h r : ℕ} (hr : p*(h+1)≤r) (s : ℕ) (w : K) :
    layer p (h+1) r s w = layer p h r s w - layer p h (r-p) (s+1) w := by
  rw [Nat.mul_succ] at hr
  have h₁ : r-p*h=(r-p*(h+1))+p := by rw [Nat.mul_succ];omega
  have h₂ : r-p-p*h=r-p*(h+1) := by rw [Nat.mul_succ];omega
  unfold layer
  rw [h₁,h₂,pow_add,pow_succ,pow_succ,map_mul]
  ring

end LocalOrder
end TripleRoot

namespace TripleRoot
open Polynomial Finset

section PHeight
variable {K : Type} [CommRing K] {L S : ℕ}

def heightP (p : ℕ) (i : Fin L × Fin S) := min (i.1.val/p) (S-1-i.2.val)

def totalP (p L S : ℕ) := ∑ i : Fin L × Fin S, heightP p i

noncomputable def layerM (p h S : ℕ) (z w : Fin L → K) :
    Matrix (Fin L × Fin S) (Fin L × Fin S) K :=
  Matrix.of fun i j ↦ eval (z j.1) ((derivative^[j.2.val])
    (layer p (min h (heightP p i)) i.1.val i.2.val (w j.1)))

theorem layerM_step {p : ℕ} (hp : 0<p) (S h : ℕ) (z w : Fin L → K) :
    (layerM p (h+1) S z w).det = (layerM p h S z w).det := by
  apply change_det _ _ (fun i ↦ i.1.val)
  intro i
  rcases le_or_gt (heightP p i) h with hl|hl
  · left
    funext j
    simp only [layerM,Matrix.of_apply,min_eq_right hl,min_eq_right (Nat.le_succ_of_le hl)]
  right
  have hr : p*(h+1) ≤ i.1.val := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hp).mp (by unfold heightP at hl;omega)
  have hs : i.2.val + 1 < S := by unfold heightP at hl;omega
  have hp' : p ≤ i.1.val := by rw [Nat.mul_succ] at hr;omega
  let k : Fin L × Fin S := (⟨i.1.val-p,by omega⟩,⟨i.2.val+1,hs⟩)
  have hk : h≤heightP p k := by
    apply le_min
    · apply (Nat.le_div_iff_mul_le hp).mpr
      rw [mul_comm h p]
      rw [Nat.mul_succ] at hr
      change p*h ≤ i.1.val-p
      omega
    unfold heightP at hl
    change h≤ S-1-(i.2.val+1)
    omega
  refine ⟨k,show i.1.val-p < i.1.val by omega,?_⟩
  funext j
  simp only [layerM,Matrix.of_apply,min_eq_left (show h+1≤heightP p i from hl),
    min_eq_left hl.le,min_eq_left hk,Pi.sub_apply,layer_next hr,iterate_derivative_sub,eval_sub]
  rfl

theorem layerM_det {p : ℕ} (hp : 0<p) (S h : ℕ) (z w : Fin L → K) :
    (layerM p h S z w).det = (interp S z w).det := by
  induction h with
  | zero =>
    congr 1
    ext i j
    simp [layerM,interp,layer_zero]
  | succ h ih => exact (layerM_step hp S h z w).trans ih

theorem interp_local {p : ℕ} (hp : 0<p) (S : ℕ) (z w : Fin L → K)
    (hw : ∀ i, (p:K) ∣ (z i)^p-w i) : (p:K)^totalP p L S ∣ (interp S z w).det := by
  rw [← layerM_det hp S S z w]
  apply row_factor
  intro i j
  have hi : heightP p i ≤ S := by unfold heightP;omega
  simp only [layerM,Matrix.of_apply,min_eq_right hi]
  exact jetDvd_layer (hw j.1) (heightP p i) i.1.val i.2.val j.2.val
end PHeight
end TripleRoot

namespace TripleRoot
open QuadraticAlgebra

abbrev QI (n : ℕ) := QuadraticAlgebra ℤ (n:ℤ) 0
abbrev QF (n p : ℕ) := QuadraticAlgebra (ZMod p) (n:ZMod p) 0

def redQ (n p : ℕ) : QI n →+* QF n p where
  toFun z := ⟨(z.re:ZMod p),(z.im:ZMod p)⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' := by intro x y; ext <;> simp
  map_mul' := by intro x y; ext <;> simp

theorem redQ_ker (n p : ℕ) (x : QI n) : redQ n p x = 0 ↔ (p:QI n) ∣ x := by
  rw [← map_natCast (algebraMap ℤ (QI n)) p,QuadraticAlgebra.algebraMap_dvd_iff]
  simp [redQ,QuadraticAlgebra.ext_iff,ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem irreducibleQ {n p : ℕ} [Fact (Nat.Prime p)] (h : R n p=0) :
    ∀ r : ZMod p, r^2 ≠ (n:ZMod p)+0*r := by
  intro r he
  have hh : r.val ∈ mods n p := by
    rw [in_mods, ← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,ZMod.natCast_zmod_val]
    exact ⟨r.val_lt,by simpa using he⟩
  exact (ne_of_gt (Finset.card_pos.mpr ⟨_,hh⟩)) h

theorem frob_omega {n p : ℕ} [Fact (Nat.Prime p)] (hp : 2<p) (h : R n p=0) :
    (QuadraticAlgebra.omega:QF n p)^p = -QuadraticAlgebra.omega := by
  have hir : ∀ r : ZMod p, r^2 ≠ (n:ZMod p) := by simpa using irreducibleQ h
  have hn : (n:ZMod p)≠0 := by
    intro e
    apply hir 0
    simp [e]
  have hz : (n:ZMod p)^(p/2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one p hn with he|he
    · obtain ⟨r,hr⟩ := (ZMod.euler_criterion p hn).mpr he
      exact (hir r (by rw [hr,pow_two])).elim
    exact he
  have ho := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have he : 2*(p/2)+1=p := by obtain ⟨u,hu⟩:=ho;omega
  conv => lhs;arg 2;rw [← he]
  rw [pow_succ,pow_mul,pow_two,omega_mul_omega_eq_algebraMap,map_zero,zero_mul,add_zero,
    ← map_pow,hz,map_neg,map_one,neg_one_mul]

theorem frob_pair {n p : ℕ} [Fact (Nat.Prime p)] (hp : 2<p) (h : R n p=0)
    (x y : ZMod p) : (⟨x,y⟩:QF n p)^p = ⟨x,-y⟩ := by
  have : CharP (QF n p) p := CharP.of_ringHom_of_ne_zero
    (algebraMap (ZMod p) (QF n p)) p (by omega)
  rw [mk_eq_add_smul_omega, mk_eq_add_smul_omega x (-y)]
  rw [Algebra.smul_def,Algebra.smul_def,add_pow_char,mul_pow,← map_pow,← map_pow,
    ZMod.pow_card,ZMod.pow_card,frob_omega hp h,map_neg,neg_mul,mul_neg]

theorem frob_lift {n p : ℕ} [Fact (Nat.Prime p)] (hp : 2<p) (h : R n p=0)
    (u v : ℕ) : (p:QI n) ∣ (⟨u,v⟩:QI n)^p-⟨u,-(v:ℤ)⟩ := by
  rw [← redQ_ker,map_sub,sub_eq_zero,map_pow]
  simpa [redQ] using frob_pair hp h (u:ZMod p) (v:ZMod p)

theorem norm_reduction (n p : ℕ) (x : QI n) :
    QuadraticAlgebra.norm (redQ n p x) = ((QuadraticAlgebra.norm x : ℤ) : ZMod p) := by
  simp [redQ,QuadraticAlgebra.norm_def]

def qp {L : ℕ} (n : ℕ) (u v : Fin L → ℕ) (i : Fin L) : QI n := ⟨u i,v i⟩
def qm {L : ℕ} (n : ℕ) (u v : Fin L → ℕ) (i : Fin L) : QI n := ⟨u i,-(v i:ℤ)⟩
def delta {L : ℕ} (S n : ℕ) (u v : Fin L → ℕ) :=
  (QuadraticAlgebra.norm ((interp S (qp n u v) (qm n u v)).det)).natAbs

theorem delta_pos {n L S : ℕ} (hL : L.Prime) (hl : 2<L) (hi : R n L=0)
    (hs : S≤L) (hs₀ : 0<S) (u v : Fin L → ℕ) (hu : ∀ i, u i < L)
    (hv : ∀ i, v i < L) (hinj : ∀ i j, u i=u j → v i=v j → i=j) :
    0 < delta S n u v := by
  have : Fact L.Prime := ⟨hL⟩
  have : Fact (∀ r : ZMod L, r^2≠(n:ZMod L)+0*r) := ⟨irreducibleQ hi⟩
  have : CharP (QF n L) L := CharP.of_ringHom_of_ne_zero
    (algebraMap (ZMod L) (QF n L)) L hL.ne_zero
  have hz : Function.Injective (redQ n L ∘ qp n u v) := by
    intro i j he
    simp [redQ,qp,QuadraticAlgebra.ext_iff,ZMod.natCast_eq_natCast_iff,Nat.ModEq,
      Nat.mod_eq_of_lt (hu i),Nat.mod_eq_of_lt (hu j),Nat.mod_eq_of_lt (hv i),
      Nat.mod_eq_of_lt (hv j)] at he
    exact hinj i j he.1 he.2
  have hw : ∀ i, (redQ n L ∘ qm n u v) i = ((redQ n L ∘ qp n u v) i)^L := by
    intro i
    simpa [redQ,qp,qm] using (frob_pair hl hi (u i:ZMod L) (v i:ZMod L)).symm
  have ht := interp_nonzero hL hs hs₀ _ _ hz hw
  rw [← map_interp] at ht
  have hd := mt (QuadraticAlgebra.norm_eq_zero_iff_eq_zero.mp) ht
  rw [norm_reduction] at hd
  apply Int.natAbs_pos.mpr
  intro h
  exact hd (by rw [h,Int.cast_zero])

theorem delta_dvd {n p L : ℕ} (hp : p.Prime) (hl : 2<p) (hi : R n p=0)
    (S : ℕ) (u v : Fin L → ℕ) : p^(2*totalP p L S) ∣ delta S n u v := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := interp_local hp.pos S (qp n u v) (qm n u v) (fun i ↦ frob_lift hl hi _ _)
  unfold delta
  rw [← Int.natCast_dvd,hx,map_mul,map_pow,QuadraticAlgebra.norm_natCast,
    Nat.cast_pow,pow_mul]
  exact dvd_mul_right _ _
end TripleRoot

namespace TripleRoot
open Finset Real

theorem fin_sum (m : ℕ) : (∑ i : Fin m, (i.val:ℝ))=(m:ℝ)*(m-1)/2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (i:ℝ))]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    ring

theorem jet_bound {L r : ℕ} (hr : r<L) {T z w : ℝ} (ht : 0<T)
    (hz : |z|≤T) (hw : |w|≤T) (s j : ℕ) :
    |jet z w r s j| ≤ exp (((r:ℝ)+s)*log T+(j:ℝ)*(log L-log T)) := by
  by_cases hj : r<j
  · simp [jet,Nat.descFactorial_eq_zero_iff_lt.mpr hj,(exp_pos _).le]
  have hp : 0<(L:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hr)
  rw [show ((r:ℝ)+s)*log T+(j:ℝ)*(log L-log T) =
    (j:ℝ)*log L+((r-j:ℕ):ℝ)*log T+(s:ℝ)*log T by
      rw [Nat.cast_sub (le_of_not_gt hj)];ring,exp_add,exp_add,
    exp_nat_mul,exp_nat_mul,exp_nat_mul,exp_log hp,exp_log ht]
  rw [jet,abs_mul,abs_mul,abs_pow,abs_pow,abs_of_nonneg (Nat.cast_nonneg _)]
  gcongr
  exact_mod_cast (Nat.descFactorial_le_pow r j).trans (Nat.pow_le_pow_left hr.le j)

theorem index_sum {L S : ℕ} (σ : Equiv.Perm (Fin L × Fin S)) (T : ℝ) :
    (∑ i, ((((σ i).1.val:ℝ)+(σ i).2.val)*log T+(i.2.val:ℝ)*(log L-log T))) =
      (L:ℝ)*S/2*((L-1)*log T+(S-1)*log L) := by
  rw [sum_add_distrib,Equiv.sum_comp σ (fun i ↦ ((i.1.val:ℝ)+i.2.val)*log T),
    ← sum_mul,← sum_mul,sum_add_distrib]
  simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,fin_sum,
    ← mul_sum]
  ring

theorem det_bound {L S : ℕ} (hl : 0<L) (hs : S≤L) (z w : Fin L → ℝ) {T : ℝ} (ht : 1≤T)
    (hz : ∀ i, |z i|≤T) (hw : ∀ i, |w i|≤T) :
    |(interp S z w).det| ≤ exp ((L:ℝ)*S/2*(L*log T+S*log L+4*log L)) := by
  have hp : 0<(L:ℝ) := by exact_mod_cast hl
  have hL : 0≤log (L:ℝ) := log_nonneg (by exact_mod_cast (show 1≤L from hl))
  have hT := log_nonneg ht
  let A := (L:ℝ)*S/2*((L-1)*log T+(S-1)*log L)
  have hb : ∀ σ : Equiv.Perm (Fin L × Fin S), |(↑↑(Equiv.Perm.sign σ) : ℝ) *
      ∏ i, (interp S z w) (σ i) i| ≤ exp A := by
    intro σ
    have hsign : |(↑↑(Equiv.Perm.sign σ) : ℝ)|=1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
    rw [abs_mul,hsign,one_mul,Finset.abs_prod,show A=_ from (index_sum σ T).symm,exp_sum]
    apply Finset.prod_le_prod (fun _ _ ↦ abs_nonneg _)
    intro i _
    exact jet_bound (σ i).1.isLt (by linarith : 0<T) (hz i.1) (hw i.1) _ _
  rw [Matrix.det_apply']
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_sum fun σ _ ↦ hb σ)
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    nsmul_eq_mul]
  have hf : ((L*S).factorial:ℝ) ≤ exp (((L*S:ℕ):ℝ)*(2*log L)) := by
    rw [exp_nat_mul,two_mul,exp_add,exp_log hp]
    exact_mod_cast (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left L (by omega : S≤L)) _)
  apply (mul_le_mul_of_nonneg_right hf (exp_pos A).le).trans
  rw [← exp_add,Real.exp_le_exp,Nat.cast_mul]
  unfold A
  nlinarith [mul_nonneg (by positivity : 0≤(L:ℝ)*S) hL,
    mul_nonneg (by positivity : 0≤(L:ℝ)*S) hT]

noncomputable def realQ {n : ℕ} {x : ℝ} (h : x^2=(n:ℝ)) : QI n →+* ℝ where
  toFun z := z.re+z.im*x
  map_zero' := by simp
  map_one' := by change ((1:ℤ):ℝ) + ((0:ℤ):ℝ)*x = 1; simp
  map_add' := by intro z w; simp; ring
  map_mul' := by intro z w; simp; rw [← h]; ring

theorem abs_norm {n : ℕ} {B : ℝ} (hb : B^2=(n:ℝ)) (z : QI n) :
    ((QuadraticAlgebra.norm z).natAbs:ℝ) =
      |realQ hb z| * |realQ ((neg_sq B).trans hb) z| := by
  rw [← abs_mul,← Int.cast_natCast (R:=ℝ),Int.natCast_natAbs,Int.cast_abs]
  congr 1
  simp [realQ,QuadraticAlgebra.norm_def]
  rw [← hb]
  ring

theorem delta_le {n L S : ℕ} (hl : 0<L) (hs : S≤L) (u v : Fin L → ℕ)
    {T B : ℝ} (ht : 1≤T) (hb : B^2=(n:ℝ)) (hb' : 0≤B)
    (huv : ∀ i, (u i:ℝ)+v i*B≤T) :
    (delta S n u v:ℝ) ≤ exp ((L:ℝ)*S*(L*log T+S*log L+4*log L)) := by
  rw [delta,abs_norm hb,map_interp,map_interp]
  have h' (x : ℝ) (he : x^2=(n:ℝ)) (hx : |x|=B) (i : Fin L) :
      |(realQ he ∘ qp n u v) i|≤T ∧ |(realQ he ∘ qm n u v) i|≤T := by
    simp only [Function.comp_apply,qp,qm,realQ,RingHom.coe_mk,MonoidHom.coe_mk,
      OneHom.coe_mk,Int.cast_natCast,Int.cast_neg]
    constructor
    · apply (abs_add_le _ _).trans
      rw [abs_mul,hx,abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _)]
      exact huv i
    apply (abs_add_le _ _).trans
    rw [abs_mul,hx,abs_neg,abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _)]
    exact huv i
  have ha := h' B hb (abs_of_nonneg hb')
  have hc := h' (-B) ((neg_sq B).trans hb) (by rw [abs_neg,abs_of_nonneg hb'])
  apply le_trans (mul_le_mul (det_bound hl hs _ _ ht (fun i ↦ (ha i).1) (fun i ↦ (ha i).2))
    (det_bound hl hs _ _ ht (fun i ↦ (hc i).1) (fun i ↦ (hc i).2))
    (abs_nonneg _) (exp_pos _).le)
  rw [← exp_add]
  exact le_of_eq (by congr 1;ring)
end TripleRoot

namespace TripleRoot
open Real

theorem choose_grid {L : ℕ} {B : ℝ} (hb : 1≤B) (hl : B≤L) :
    ∃ u v : Fin L → ℕ, (∀ i, u i < L) ∧ (∀ i, v i < L) ∧
      (∀ i j, u i=u j → v i=v j → i=j) ∧
      (∀ i, (u i:ℝ) + v i*B ≤ 2*√((L:ℝ)*B)) := by
  have hp : 0<B := by linarith
  have hL : 0<(L:ℝ) := by linarith
  let a := √((L:ℝ)*B)
  let b := √((L:ℝ)/B)
  have ha : 0≤a := sqrt_nonneg _
  have hbb : 0≤b := sqrt_nonneg _
  have h₁ : b*B=a := by
    apply (sq_eq_sq₀ (by positivity) ha).mp
    rw [mul_pow,show b^2=(L:ℝ)/B from Real.sq_sqrt (by positivity),
      show a^2=L*B from Real.sq_sqrt (by positivity)]
    field_simp
  have h₂ : a*b=L := by
    rw [← h₁,show b*B*b=b^2*B by ring,show b^2=(L:ℝ)/B from Real.sq_sqrt (by positivity)]
    field_simp
  have ha' : a≤L := (sq_le_sq₀ ha hL.le).mp (by
    rw [show a^2=L*B from Real.sq_sqrt (by positivity)]
    nlinarith)
  have hb' : b≤L := le_trans (by nlinarith [h₁] : b≤a) ha'
  have hs : L ≤ ⌈a⌉₊ * ⌈b⌉₊ := by
    have := mul_le_mul (Nat.le_ceil a) (Nat.le_ceil b) hbb (Nat.cast_nonneg _)
    rw [h₂] at this
    exact_mod_cast this
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α:=Fin L) (β:=Fin ⌈a⌉₊ × Fin ⌈b⌉₊) (by simpa using hs)
  refine ⟨fun i ↦ (f i).1.val,fun i ↦ (f i).2.val,?_,?_,?_,?_⟩
  · exact fun i ↦ (f i).1.isLt.trans_le (Nat.ceil_le.mpr ha')
  · exact fun i ↦ (f i).2.isLt.trans_le (Nat.ceil_le.mpr hb')
  · exact fun i j hu hv ↦ f.injective (Prod.ext (Fin.ext hu) (Fin.ext hv))
  intro i
  have hu := Nat.lt_ceil.mp (f i).1.isLt
  have hv := Nat.lt_ceil.mp (f i).2.isLt
  change ((f i).1.val:ℝ)+(f i).2.val*B≤2*a
  nlinarith
end TripleRoot

namespace TripleRoot
open Finset Real

theorem sum_sq_lb (m : ℕ) :
    (∑ i : Fin m, (i.val:ℝ)^2) ≤ (m:ℝ)^3/3 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (i:ℝ)^2)]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.cast_succ]
    nlinarith [Nat.cast_nonneg (α:=ℝ) m]

theorem val_sum {p L S : ℕ} (hp : 0<p) (r : Fin L) :
    (S:ℝ)*(r.val:ℝ)/p-S-(r.val:ℝ)^2/(p:ℝ)^2 ≤
      ∑ j : Fin S, (heightP p (r,j):ℝ) := by
  let f := r.val/p
  have h : (f:ℝ)*(S-f) ≤ ∑ j : Fin S, (heightP p (r,j):ℝ) := by
    rw [show (∑ j : Fin S, (heightP p (r,j):ℝ)) =
        ∑ s ∈ range S, ((min f (S-1-s) : ℕ):ℝ) from
        Fin.sum_univ_eq_sum_range (fun s ↦ ((min f (S-1-s):ℕ):ℝ)) S]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.sub_le S f)) (fun i _ _ ↦ Nat.cast_nonneg _))
    have hh : ∑ s ∈ range (S-f), ((min f (S-1-s):ℕ):ℝ) = ((S-f:ℕ):ℝ)*f := by
      calc
        _ = ∑ _s ∈ range (S-f), (f:ℝ) := by
          apply sum_congr rfl
          intro s hs
          rw [min_eq_left (by have := mem_range.mp hs;omega)]
        _ = _ := by simp
    rw [hh,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _ )
    by_cases hf : f≤S
    · rw [Nat.cast_sub hf]
    have hf2 : (S:ℝ)≤f := by exact_mod_cast le_of_not_ge hf
    exact (sub_nonpos.mpr hf2).trans (by positivity)
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp
  have h1 : (f:ℝ) ≤ (r.val:ℝ)/p := (le_div_iff₀ hp').mpr (by
    exact_mod_cast Nat.div_mul_le_self r.val p)
  have h2 : (r.val:ℝ)/p ≤ (f:ℝ)+1 := (div_le_iff₀ hp').mpr (by
    exact_mod_cast (show r.val ≤ (f+1)*p by rw [Nat.succ_mul];exact (Nat.lt_div_mul_add hp).le))
  apply le_trans _ h
  rw [← div_pow,mul_div_assoc]
  nlinarith [sq_le_sq₀ (by positivity : 0≤(f:ℝ)) (by positivity : 0≤(r.val:ℝ)/p) |>.mpr h1,
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) S)]

theorem val_lower {p L S : ℕ} (hp : 0<p) (hl : 0<L) (hs : 0<S) :
    1/(p:ℝ) ≤ (2*totalP p L S:ℝ)/((L:ℝ)^2*S)+(2+1/(p:ℝ))/L+2*L/(3*S*(p:ℝ)^2) := by
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp
  have hl' : 0<(L:ℝ) := by exact_mod_cast hl
  have hs' : 0<(S:ℝ) := by exact_mod_cast hs
  have hh := sum_le_sum (s:=univ) (fun r (_ : r∈(univ:Finset (Fin L))) ↦ val_sum (S:=S) hp r)
  rw [sum_sub_distrib,sum_sub_distrib,← sum_div,←sum_div,← mul_sum,fin_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have hv : ((totalP p L S):ℝ) = ∑ r : Fin L, ∑ j : Fin S, (heightP p (r,j):ℝ) := by
    rw [totalP,Fintype.sum_prod_type]
    push_cast
    rfl
  rw [← hv] at hh
  have he := div_le_div_of_nonneg_right (sum_sq_lb L) (sq_nonneg (p:ℝ))
  have hw : S*((L:ℝ)*(L-1)/2)/p-L*S-((L:ℝ)^3/3)/(p:ℝ)^2 ≤ totalP p L S := by
    linarith
  field_simp at hw ⊢
  linarith
end TripleRoot

namespace TripleRoot
open Finset Real

theorem factor_log {n : ℕ} (hn : 0<n) :
    log (n:ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p:ℝ)*log p := by
  have h : (∏ p ∈ n.primeFactors, (p:ℝ)^(n.factorization p))=(n:ℝ) := by
    exact_mod_cast Nat.prod_factorization_pow_eq_self hn.ne'
  have hf (p : ℕ) (hp : p∈n.primeFactors) : (p:ℝ)^(n.factorization p)≠0 := by
    have := (Nat.mem_primeFactors.mp hp).1.pos
    positivity
  conv => lhs;rw [← h,log_prod hf]
  simp only [Real.log_pow]

theorem valuation_log {n : ℕ} {E : Finset ℕ} (e : ℕ → ℕ) (hn : 0<n)
    (hp : ∀ p ∈ E, Nat.Prime p) (hd : ∀ p ∈ E, p^(e p) ∣ n) :
    ∑ p ∈ E, (e p:ℝ)*log p ≤ log (n:ℝ) := by
  have hu : ∑ p ∈ E, (n.factorization p:ℝ)*log p ≤ log (n:ℝ) := by
    rw [factor_log hn]
    calc
      _ = ∑ p ∈ E ∩ n.primeFactors, (n.factorization p:ℝ)*log p := by
        symm
        apply Finset.sum_subset (inter_subset_left ..)
        intro p h he
        have h' : n.factorization p = 0 := by
          by_contra ht
          exact he (mem_inter.mpr ⟨h,Finsupp.mem_support_iff.mpr ht⟩)
        simp [h']
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (inter_subset_right ..) (fun p _ _ ↦
        mul_nonneg (by positivity) (Real.log_natCast_nonneg _))
  apply le_trans _ hu
  apply sum_le_sum
  intro p h
  have he := ((hp p h).pow_dvd_iff_le_factorization hn.ne').mp (hd p h)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (Real.log_natCast_nonneg _)

theorem fact_log (n : ℕ) :
    log (n.factorial:ℝ) = ∑ p ∈ ps (n:ℝ), (n.factorial.factorization p:ℝ)*log p := by
  have h : n.factorial.primeFactors=ps (n:ℝ) := by
    ext p
    rw [Nat.mem_primeFactors,in_ps (Nat.cast_nonneg n),Nat.cast_le]
    constructor
    · exact fun ⟨hp,hd,_⟩ ↦ ⟨hp,hp.dvd_factorial.mp hd⟩
    exact fun ⟨hp,hl⟩ ↦ ⟨hp,hp.dvd_factorial.mpr hl,Nat.factorial_ne_zero _⟩
  rw [factor_log (Nat.factorial_pos n),h]

theorem factorial_floor {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (n:ℝ)/p-1 ≤ (n.factorial.factorization p:ℝ) ∧
    (n.factorial.factorization p:ℝ) ≤ (n:ℝ)/p + 2*n/(p:ℝ)^2 := by
  have hp' : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have hpp : (0:ℝ)<p := by linarith
  have hf : n/p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (by omega : Nat.log p n < Nat.log p n + 2)]
    simpa using Finset.single_le_sum (f:=fun i ↦ n / p^i) (fun _ _ ↦ Nat.zero_le _)
      (show 1∈Ico 1 (Nat.log p n+2) by simp)
  constructor
  · apply le_trans _ (Nat.cast_le.mpr hf)
    rw [sub_le_iff_le_add,div_le_iff₀ hpp]
    exact_mod_cast (show n≤(n/p+1)*p by rw [Nat.succ_mul];exact (Nat.lt_div_mul_add hp.pos).le)
  apply le_trans (Nat.cast_le.mpr (Nat.factorization_factorial_le_div_pred hp n))
  have hq : ((n/(p-1):ℕ):ℝ) ≤ n/((p:ℝ)-1) := by
    rw [le_div_iff₀ (by linarith : 0<(p:ℝ)-1)]
    have h : 1≤p := hp.pos
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub h]
    exact_mod_cast (Nat.div_mul_le_self n (p-1))
  apply hq.trans
  have hpm : 0<(p:ℝ)-1 := by linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg (α:=ℝ) n)]

theorem log_factorial_bound {n : ℕ} (hn : 0<n) :
    (n:ℝ)*log n-n ≤ log (n.factorial:ℝ) ∧ log (n.factorial:ℝ) ≤ (n:ℝ)*log n := by
  constructor
  · induction n with
    | zero => omega
    | succ n ih =>
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,log_mul (by positivity)
        (by have := Nat.factorial_pos n;positivity)]
      by_cases h : n=0
      · simp [h]
      have hn' : 0<(n:ℝ) := by positivity
      have he := log_le_sub_one_of_pos (show 0<((n:ℝ)+1)/n by positivity)
      rw [Real.log_div (by positivity) hn'.ne'] at he
      have ha := mul_le_mul_of_nonneg_left he hn'.le
      rw [show (n:ℝ)*(((n:ℝ)+1)/n-1)=1 by field_simp;ring] at ha
      linarith [ih (by omega)]
  · rw [← log_pow]
    have := Nat.factorial_pos n
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow n)
end TripleRoot

namespace TripleRoot
open Finset Real

noncomputable def mwt (p : ℕ) := log (p:ℝ)/p
noncomputable def M (X : ℝ) := ∑ p ∈ ps X, mwt p

theorem mwt_nonneg (p : ℕ) : 0 ≤ mwt p :=
  div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg _)

theorem theta_bound {x : ℝ} (hx : 0≤x) (E : Finset ℕ) (h : E ⊆ ps x) :
    ∑ p ∈ E, log (p:ℝ) ≤ 7/5*x := by
  apply le_trans _ ((Chebyshev.theta_le_log4_mul_x hx).trans
    (mul_le_mul_of_nonneg_right (show log 4 ≤ 7/5 by
      rw [show (4:ℝ)=2^2 by norm_num,log_pow]
      norm_num
      linarith [log_two_lt_d9]) hx))
  rw [Chebyshev.theta_eq_sum_Icc]
  apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ ↦ log_natCast_nonneg _)
  intro p hp
  obtain ⟨hm,hp'⟩ := mem_filter.mp (h hp)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,(mem_Icc.mp hm).2⟩,hp'⟩

theorem mertens_nat {n : ℕ} (hn : 0<n) :
    log (n:ℝ)-5 ≤ M (n:ℝ) ∧ M (n:ℝ) ≤ log (n:ℝ)+7/5 := by
  have hn' : 0<(n:ℝ) := by positivity
  have ha := log_factorial_bound hn
  have hm : (n:ℝ)*M n - ∑ p ∈ ps n, log (p:ℝ) ≤ log (n.factorial:ℝ) := by
    rw [M,mul_sum,←sum_sub_distrib,fact_log]
    apply sum_le_sum
    intro p h
    have he := (factorial_floor ((in_ps hn'.le).mp h).1 n).1
    apply le_trans _ (mul_le_mul_of_nonneg_right he (log_natCast_nonneg p))
    unfold mwt
    exact le_of_eq (by ring)
  have hh : log (n.factorial:ℝ) ≤ (n:ℝ)*M n + n/2 * ∑ p ∈ ps n, 4*log (p:ℝ)/(p:ℝ)^2 := by
    rw [fact_log,M,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro p h
    have he := (factorial_floor ((in_ps hn'.le).mp h).1 n).2
    apply (mul_le_mul_of_nonneg_right he (log_natCast_nonneg p)).trans
    unfold mwt
    exact le_of_eq (by ring)
  have hl : ∑ p ∈ ps n, 4*log (p:ℝ)/(p:ℝ)^2 ≤ 8 := by
    apply le_trans _ (sum_loss ⌊(n:ℝ)⌋₊)
    apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
    intro p _ _
    have := log_natCast_nonneg p
    positivity
  have ht := theta_bound hn'.le (ps n) (by rfl)
  constructor
  · apply le_of_mul_le_mul_left _ hn'
    linarith [mul_le_mul_of_nonneg_left hl hn'.le]
  apply le_of_mul_le_mul_left _ hn'
  linarith

theorem mertens {x : ℝ} (hx : 1≤x) :
    log x-6 ≤ M x ∧ M x≤ log x+7/5 := by
  have hn := Nat.floor_pos.mpr hx
  have hp : 0<(⌊x⌋₊:ℝ) := by exact_mod_cast hn
  have hle := Nat.floor_le (by linarith : 0≤x)
  have ht : ((⌊x⌋₊):ℝ)+1≤2*(⌊x⌋₊:ℝ) := by
    have : (1:ℝ)≤⌊x⌋₊ := by exact_mod_cast (show 1≤⌊x⌋₊ from hn)
    linarith
  have hq := Real.log_le_log (by linarith : 0<x) ((Nat.lt_floor_add_one x).le.trans ht)
  rw [log_mul (by norm_num) hp.ne'] at hq
  have hh := mertens_nat hn
  rw [show M (⌊x⌋₊:ℝ)=M x by simp [M,ps]] at hh
  constructor
  · linarith [log_two_lt_d9]
  linarith [Real.log_le_log hp hle]
end TripleRoot

namespace TripleRoot
open Finset Real

theorem tail_step {x y a : ℝ} (hx : 0<x) (hy : x≤y) (ha : a≤7/5*x) :
    14/5/y-a/y^2 ≤ 14/5/x-a/x^2 := by
  have hy' : 0<y := by linarith
  have hc : 0≤14/5*x*y-a*(x+y) := by
    nlinarith [mul_le_mul_of_nonneg_right ha (show 0≤x+y by linarith)]
  have hd := mul_nonneg (sub_nonneg.mpr hy) hc
  field_simp
  linarith only [hd]

theorem tail_weight_aux (E : Finset ℕ) (x : ℝ) (hx : 128≤x)
    (h : ∀ p ∈ E, p.Prime ∧ 128<p ∧ (p:ℝ)≤x) :
    (∑ p ∈ E, log (p:ℝ)/(p:ℝ)^2) + (14/5/x-(∑ p ∈ E, log (p:ℝ))/x^2) ≤ 14/5/128 := by
  induction E using Finset.strongInductionOn generalizing x with
  | _ E ih =>
    have hx' : 0<x := by linarith
    rcases E.eq_empty_or_nonempty with rfl|hne
    · simp only [sum_empty,zero_add,zero_div,sub_zero]
      gcongr
    let m := E.max' hne
    have hm : m∈E := E.max'_mem hne
    have hml : (128:ℝ) ≤ m := by exact_mod_cast (h m hm).2.1.le
    have hp : 0<(m:ℝ) := by linarith
    have hq := theta_bound hp.le E (by
      intro p he
      exact (in_ps hp.le).mpr ⟨(h p he).1,by exact_mod_cast E.le_max' p he⟩)
    have ht := tail_step hp (h m hm).2.2 hq
    have hs := ih (E.erase m) (erase_ssubset hm) m hml (by
      intro p he
      have h' := (mem_erase.mp he).2
      exact ⟨(h p h').1,(h p h').2.1,by exact_mod_cast E.le_max' p h'⟩)
    apply le_trans (add_le_add_right ht _)
    rw [← Finset.add_sum_erase E (fun p : ℕ ↦ log (p:ℝ)/(p:ℝ)^2) hm,
      ← Finset.add_sum_erase E (fun p : ℕ ↦ log (p:ℝ)) hm,add_div]
    linarith

theorem tail_weight {E : Finset ℕ} {x : ℝ} (hx : 128≤x)
    (h : ∀ p ∈ E, p.Prime ∧ 128<p ∧ (p:ℝ)≤x) :
    ∑ p ∈ E, log (p:ℝ)/(p:ℝ)^2 ≤ 14/5/128 := by
  have hp : 0<x := by linarith
  have hq := theta_bound hp.le E (by
    intro p he
    exact (in_ps hp.le).mpr ⟨(h p he).1,(h p he).2.2⟩)
  have hr : (∑ p ∈ E, log (p:ℝ))/x^2 ≤ 14/5/x := by
    apply le_trans (div_le_div_of_nonneg_right hq (sq_nonneg _))
    field_simp
    linarith
  linarith [tail_weight_aux E x hx h]
end TripleRoot

namespace TripleRoot
open Finset Real

noncomputable def inert (n : ℕ) (x : ℝ) := (ps x).filter (fun p ↦ 128<p ∧ R n p=0)
noncomputable def weightI (n : ℕ) (x : ℝ) := ∑ p ∈ inert n x, mwt p

theorem inert_spec {n p : ℕ} {x : ℝ} (hx : 0≤x) (h : p ∈ inert n x) :
    p.Prime ∧ 128<p ∧ (p:ℝ)≤x ∧ R n p=0 := by
  obtain ⟨hp,hl,hr⟩ := mem_filter.mp h
  obtain ⟨hp',hx'⟩ := (in_ps hx).mp hp
  exact ⟨hp',hl,hx',hr⟩

theorem val_error {p L S : ℕ} (hp : 128<p) (hl : 0<L) (hs : L≤129*S) :
    mwt p ≤ (((2*totalP p L S:ℕ):ℝ)*log p)/((L:ℝ)^2*S) +
      (21/10/(L:ℝ))*log p + 86*(log p/(p:ℝ)^2) := by
  have hs' : (L:ℝ)≤129*S := by exact_mod_cast hs
  have hl' : 0<(L:ℝ) := by exact_mod_cast hl
  have hS : 0<S := by omega
  have hp' : (128:ℝ)<p := by exact_mod_cast hp
  have h₁ : 2+1/(p:ℝ)≤21/10 := by
    have ht : 1/(p:ℝ)≤1/128 := by gcongr
    linarith
  have h₂ : 2*(L:ℝ)/(3*S*(p:ℝ)^2) ≤ 86/(p:ℝ)^2 := by
    field_simp
    linarith
  have hh := val_lower (show 0<p by omega) hl hS
  have he := ((add_le_add (add_le_add (le_refl ((2*totalP p L S:ℝ)/((L:ℝ)^2*S)))
    (div_le_div_of_nonneg_right h₁ hl'.le)) h₂))
  have hx := mul_le_mul_of_nonneg_right (hh.trans he) (log_natCast_nonneg p)
  unfold mwt
  push_cast
  rw [show log (p:ℝ)/p=1/(p:ℝ)*log p by ring]
  apply hx.trans
  exact le_of_eq (by ring)

theorem det_weight {n L S : ℕ} (hl : 128≤L) (hs : L≤129*S)
    (u v : Fin L → ℕ) (hd : 0<delta S n u v) :
    weightI n L ≤ log (delta S n u v:ℝ)/((L:ℝ)^2*S)+5 := by
  let E := inert n (L:ℝ)
  have h₁ : (128:ℝ)≤L := by exact_mod_cast hl
  have h₂ : 0<(L:ℝ) := by linarith
  have hp (p : ℕ) (h : p∈E) := inert_spec h₂.le h
  have hu := valuation_log (E:=E) (fun p ↦ 2*totalP p L S) hd
    (fun p h ↦ (hp p h).1)
    (fun p h ↦ delta_dvd (hp p h).1 (lt_trans (by decide) (hp p h).2.1)
      (hp p h).2.2.2 S u v)
  have hq := theta_bound h₂.le E (filter_subset ..)
  have ht := tail_weight (E:=E) h₁ (fun p h ↦
    ⟨(hp p h).1,(hp p h).2.1,(hp p h).2.2.1⟩)
  have hh := sum_le_sum (s:=E) (fun p h ↦ val_error (hp p h).2.1 (by omega) hs)
  rw [sum_add_distrib,sum_add_distrib,← sum_div,← mul_sum,← mul_sum] at hh
  apply hh.trans
  have he := div_le_div_of_nonneg_right hu (by positivity : 0≤(L:ℝ)^2*S)
  have hv := mul_le_mul_of_nonneg_left hq (by positivity : 0≤(21:ℝ)/10/L)
  rw [show 21/10/(L:ℝ)*(7/5*L)=147/50 by field_simp;ring] at hv
  linarith only [he,hv,ht]
end TripleRoot

namespace TripleRoot
open Finset Real

theorem low_error {y : ℝ} (hy : 65536≤y) : 4*log y/y ≤ 1/4 := by
  have hp : 0<y := by linarith
  have hs : 256≤√y := (le_sqrt (by norm_num) hp.le).mpr (by linarith)
  have he := log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
  rw [Real.log_sqrt hp.le] at he
  rw [div_le_iff₀ hp]
  nlinarith [Real.sq_sqrt hp.le]

theorem large_inert {n L : ℕ} (hn : cutoff≤n) (hp : L.Prime) (hi : R n L=0)
    (h : 2^20*√(n:ℝ) ≤ L) :
    weightI n L ≤ (1/2+1/128)*log L + log (4*(n:ℝ))/4 + 6 := by
  let S := L/128
  let B := √(n:ℝ)
  let T := 2*√((L:ℝ)*B)
  have hn' : 1≤n := (show 1≤cutoff by decide).trans hn
  have hb : 1≤B := Real.one_le_sqrt.mpr (by exact_mod_cast hn')
  have hb' : 0<B := by linarith
  change 2^20*B≤L at h
  have hl : (65536:ℝ)≤L := by linarith
  have hl' : 65536≤L := by exact_mod_cast hl
  have hL : 0<(L:ℝ) := by linarith
  have hs : L≤129*S := by unfold S;omega
  have hs' : S≤L := Nat.div_le_self _ _
  have hs₀ : 0<S := by omega
  have hS : 0<(S:ℝ) := by exact_mod_cast hs₀
  have ht : 1≤T := by
    unfold T
    have hu := Real.one_le_sqrt.mpr (show 1≤(L:ℝ)*B by nlinarith)
    linarith
  obtain ⟨u,v,hu,hv,hinj,hz⟩ := choose_grid hb (by linarith : B≤L)
  have hd := delta_pos hp (by omega) hi hs' hs₀ u v hu hv hinj
  have hd' := delta_le hp.pos hs' u v ht (show B^2=(n:ℝ) from Real.sq_sqrt (by positivity)) hb'.le hz
  have hd'' := (Real.log_le_iff_le_exp (by exact_mod_cast hd : 0<(delta S n u v:ℝ))).mpr hd'
  have hw := det_weight (by omega) hs u v hd
  have hmain : weightI n L ≤ log T + (S:ℝ)/L*log L + 4*log L/L + 5 := by
    apply hw.trans
    gcongr
    apply (div_le_div_of_nonneg_right hd'' (by positivity : 0≤(L:ℝ)^2*S)).trans
    exact le_of_eq (by field_simp)
  have hsmax : (S:ℝ)/L ≤ 1/128 := by
    rw [div_le_div_iff₀ hL (by norm_num : (0:ℝ)<128),one_mul]
    exact_mod_cast (Nat.div_mul_le_self L 128)
  have ht' : log T ≤ log 2+log L/2+log (4*(n:ℝ))/4 := by
    unfold T
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_sqrt (by positivity),
        Real.log_mul hL.ne' hb'.ne',show log B=log (n:ℝ)/2 from Real.log_sqrt (by positivity)]
    have he : log (n:ℝ)≤log (4*(n:ℝ)) := Real.log_le_log (by positivity) (by linarith)
    linarith
  linarith [Real.log_two_lt_d9,low_error hl,
    mul_le_mul_of_nonneg_right hsmax (log_natCast_nonneg L)]
end TripleRoot

namespace TripleRoot
open Finset Real

theorem one_ramified {n p : ℕ} (hp : p.Prime) (hl : 2<p) (h : R n p=1) : p ∣ n := by
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (show (mods n p).card=1 from h)
  have hm : x ∈ mods n p := by rw [hx];simp
  obtain ⟨hx',he⟩ := in_mods.mp hm
  by_cases hzero : x=0
  · rw [hzero,zero_pow (by decide : 2≠0)] at he
    exact Nat.modEq_zero_iff_dvd.mp he.symm
  have ht : (p-x)^2 ≡ n [MOD p] := by
    refine Nat.ModEq.trans ?_ he
    rw [Nat.modEq_iff_dvd,Nat.cast_pow,Nat.cast_pow,Nat.cast_sub hx'.le]
    exact ⟨2*(x:ℤ)-p,by ring⟩
  have hb : p-x ∈ mods n p := in_mods.mpr ⟨by omega,ht⟩
  rw [hx,mem_singleton] at hb
  obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
  omega

noncomputable def chi (n p : ℕ) := ((R n p:ℝ)-1)*mwt p
noncomputable def Csum (n : ℕ) (x : ℝ) := ∑ p ∈ ps x, chi n p

theorem chi_ge {n p : ℕ} : -mwt p ≤ chi n p := by
  unfold chi
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (R n p)) (mwt_nonneg p)]

theorem chi_nn {n p : ℕ} (h : R n p ≠ 0) : 0≤chi n p := by
  have hr : (1:ℝ) ≤ R n p := by exact_mod_cast (show 1 ≤ R n p by omega)
  exact mul_nonneg (by linarith) (mwt_nonneg p)

theorem chi_err {n p : ℕ} (hp : p.Prime) :
    mwt p ≤ chi n p + 2*(if p≤128 then mwt p else 0) +
      2*(if 128<p ∧ R n p=0 then mwt p else 0) +
      (if p ∣ n then log (p:ℝ) else 0)/128 := by
  have hr : 0≤(if p ∣ n then log (p:ℝ) else 0) := by
    split
    · exact log_natCast_nonneg p
    exact le_rfl
  have hc := chi_ge (n:=n) (p:=p)
  by_cases hl : p≤128
  · rw [if_pos hl,if_neg (by omega : ¬(128<p ∧ R n p=0))]
    linarith
  rw [if_neg hl]
  by_cases h0 : R n p=0
  · rw [if_pos (show 128<p ∧ R n p=0 from ⟨by omega,h0⟩)]
    linarith
  rw [if_neg (show ¬(128<p ∧ R n p=0) by tauto)]
  by_cases h1 : R n p=1
  · rw [if_pos (one_ramified hp (by omega) h1)]
    have he : mwt p ≤ log (p:ℝ)/128 := div_le_div_of_nonneg_left
      (log_natCast_nonneg _) (by norm_num) (by exact_mod_cast (show 128≤p by omega))
    linarith [chi_nn h0]
  have he : (2:ℝ)≤ R n p := by exact_mod_cast (show 2≤ R n p by omega)
  unfold chi
  linarith [mul_le_mul_of_nonneg_right he (mwt_nonneg p)]

theorem Csum_lo {x : ℝ} (hx : 1≤x) {n : ℕ} (hn : 0<n) :
    M x ≤ Csum n x + 2*M 128 + 2*weightI n x + log (n:ℝ)/128 := by
  have hp (p : ℕ) (h : p∈ps x) := ((in_ps (by linarith : 0≤x)).mp h).1
  have hs := sum_le_sum (s:=ps x) (fun p h ↦ chi_err (n:=n) (hp p h))
  simp only [sum_add_distrib,←mul_sum,←sum_div,←sum_filter] at hs
  have hh : (∑ p ∈ (ps x).filter (·≤128), mwt p) ≤ M 128 := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ ↦ mwt_nonneg _)
    intro p h
    obtain ⟨hm,hl⟩ := mem_filter.mp h
    exact (in_ps (by norm_num : (0:ℝ)≤128)).mpr ⟨hp p hm,by exact_mod_cast hl⟩
  have ht : ∑ p ∈ (ps x).filter (· ∣ n), log (p:ℝ) ≤ log (n:ℝ) := by
    simpa using valuation_log (E:=(ps x).filter (· ∣ n)) (fun _ ↦ 1) hn
      (fun p h ↦ hp p (mem_filter.mp h).1)
      (fun p h ↦ by rw [pow_one];exact (mem_filter.mp h).2)
  apply hs.trans
  unfold Csum weightI inert
  gcongr

theorem M128 : M 128 ≤ 63/10 := by
  have h := (mertens (show (1:ℝ)≤128 by norm_num)).2
  rw [show log 128=7*log 2 by rw [show (128:ℝ)=2^7 by norm_num, log_pow];norm_num] at h
  linarith [Real.log_two_lt_d9]
end TripleRoot

namespace TripleRoot
open Finset Real

theorem Csum_inert {n L : ℕ} (hn : cutoff≤n) (hp : L.Prime) (hi : R n L=0) :
    -log (L:ℝ)/64-65/128*log (4*(n:ℝ))-153/5 ≤ Csum n L := by
  have hn' : 0<n := (show 0<cutoff by decide).trans_le hn
  have hp' : (1:ℝ)≤L := by exact_mod_cast (show 1≤L from hp.pos)
  have ht := (log_root hn).1
  have hu : log (n:ℝ) ≤ log (4*(n:ℝ)) := log_le_log (by positivity) (by linarith)
  have hm := mertens hp'
  by_cases h : 2^20*√(n:ℝ)≤L
  · have he := large_inert hn hp hi h
    linarith [Csum_lo hp' hn',M128]
  have hs := log_le_log (by linarith : 0<(L:ℝ)) (le_of_not_ge h)
  rw [Real.log_mul (by norm_num) (by positivity),log_pow,Real.log_sqrt (by positivity)] at hs
  norm_num at hs
  have hc : -M L ≤ Csum n L := by
    rw [M,←sum_neg_distrib,Csum]
    exact sum_le_sum (fun p _ ↦ chi_ge)
  linarith [Real.log_two_lt_d9,log_natCast_nonneg L]

theorem Csum_all {n : ℕ} (hn : cutoff≤n) {x : ℝ} (hx : 1≤x) :
    -log x/64-65/128*log (4*(n:ℝ))-153/5 ≤ Csum n x := by
  let E := (ps x).filter (fun p ↦ R n p=0)
  have ht := (log_root hn).1
  have hx' : 0≤x := by linarith
  rcases E.eq_empty_or_nonempty with h|h
  · have he : 0≤Csum n x := sum_nonneg (fun p hp ↦ chi_nn (fun hz ↦
      (show p∉E by simp [h]) (mem_filter.mpr ⟨hp,hz⟩)))
    linarith [Real.log_nonneg hx]
  let L := E.max' h
  have hm : L∈E := E.max'_mem h
  obtain ⟨hp,hi⟩ := mem_filter.mp hm
  obtain ⟨hp',hl⟩ := (in_ps hx').mp hp
  have hl' : 0<(L:ℝ) := by exact_mod_cast hp'.pos
  have hsub : ps (L:ℝ) ⊆ ps x := by
    intro p he
    obtain ⟨hq,hp⟩ := (in_ps hl'.le).mp he
    exact (in_ps hx').mpr ⟨hq,hp.trans hl⟩
  have he : Csum n L ≤ Csum n x := by
    apply sum_le_sum_of_subset_of_nonneg hsub
    intro p hp hn'
    apply chi_nn
    intro hz
    have hi' : p∈E := mem_filter.mpr ⟨hp,hz⟩
    exact hn' ((in_ps hl'.le).mpr ⟨((in_ps hx').mp hp).1,by exact_mod_cast E.le_max' p hi'⟩)
  linarith [Csum_inert hn hp' hi,log_le_log hl' hl]

theorem prime_profile : Profile := by
  intro n hn _ x hx
  have h : ∑ p ∈ ps x, base n p = M x + Csum n x := by
    rw [M,Csum,←sum_add_distrib]
    apply sum_congr rfl
    intro p _
    unfold base chi mwt
    ring
  rw [h]
  linarith [Csum_all hn hx,(mertens hx).1,(log_root hn).1]

end TripleRoot

-- Restriction to the R2 hypotheses by @vavo.
theorem OMA.solution : OMA.R_oeis_a393710_R2.H1 := by
  intro t
  exact (TripleRoot.all_growth (TripleRoot.lower_of_prime
    (TripleRoot.profile_prime TripleRoot.prime_profile)) t).subset fun _ h => h.1
