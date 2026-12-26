import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.List.Lemmas




/-!
# OEIS A256224: permutation conjecture

Source: https://oeis.org/A256224
Credit: @max-otc

Claim: the sequence a(1)=1, a(2)=2, a(3)=3, and for n ≥ 4 a(n) is the smallest number not occurring earlier
such that gcd(a(n-2), a(n)) is a prime power (not 1) and gcd(a(n-1), a(n)) = 1, is a permutation of the
positive integers (every positive integer occurs, and no two indices give the same value).
Conventions: offset 1; terms are built as a reversed list (latest term first); the minimum is taken with sInf.
The OEIS comment says the sequence is infinite, so the set is nonempty and sInf is the true minimum.
-/

namespace OMA.S_oeis_a256224

/-- Reversed list of the first k+3 terms (latest term at the head). -/
noncomputable def f : ℕ → List ℕ
  | 0 => [3, 2, 1]
  | k + 1 =>
    sInf {m : ℕ | m ∉ f k ∧ IsPrimePow (Nat.gcd ((f k).getD 1 0) m) ∧
        Nat.gcd ((f k).getD 0 0) m = 1} :: f k

/-- A256224 with offset 1. -/
noncomputable def a (n : ℕ) : ℕ := ((f n).reverse).getD (n - 1) 0

end OMA.S_oeis_a256224

-- Adapted from @jh005479-sudo, #162630, and @perturbedmuffin, #149298.
namespace Entry
open OMA.S_oeis_a256224
noncomputable section
theorem adm_nonempty (L : List ℕ) (hy : 2 ≤ L.getD 1 0)
    (hxy : Nat.gcd (L.getD 0 0) (L.getD 1 0) = 1) :
    {m : ℕ | m ∉ L ∧ IsPrimePow (Nat.gcd (L.getD 1 0) m) ∧
      Nat.gcd (L.getD 0 0) m = 1}.Nonempty := by
  set x := L.getD 0 0
  set y := L.getD 1 0
  obtain ⟨q, hq, hqy⟩ := Nat.exists_prime_and_dvd (show y ≠ 1 by omega)
  have hqx : ¬ q ∣ x := by
    intro hqx
    have := Nat.dvd_gcd hqx hqy
    rw [hxy] at this
    exact hq.not_dvd_one this
  set E := L.sum + 1 with hE
  refine ⟨q ^ E, ?_, ?_, ?_⟩
  · intro hmem
    have h1 := List.le_sum_of_mem hmem
    have h2 : E < q ^ E := Nat.lt_pow_self hq.one_lt
    omega
  · obtain ⟨j, hj, hjd⟩ := (Nat.dvd_prime_pow hq).mp (Nat.gcd_dvd_right y (q ^ E))
    have hj0 : 0 < j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · exfalso
        rw [h, pow_zero] at hjd
        have := Nat.dvd_gcd hqy (dvd_pow_self q (show E ≠ 0 by omega))
        rw [hjd] at this
        exact hq.not_dvd_one this
      · exact h
    rw [hjd]
    exact ⟨q, j, hq.prime, hj0, rfl⟩
  · exact Nat.Coprime.pow_right E ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqx).symm

theorem f_succ (k : ℕ) : f (k + 1) =
    sInf {m : ℕ | m ∉ f k ∧ IsPrimePow (Nat.gcd ((f k).getD 1 0) m) ∧
      Nat.gcd ((f k).getD 0 0) m = 1} :: f k := rfl

theorem inv (k : ℕ) : (f k).Nodup ∧ (∀ z ∈ f k, 1 ≤ z) ∧ 1 ∈ f k ∧ (f k).length = k + 3 ∧
    2 ≤ (f k).getD 0 0 ∧ 2 ≤ (f k).getD 1 0 ∧ Nat.gcd ((f k).getD 0 0) ((f k).getD 1 0) = 1 := by
  induction k with
  | zero => refine ⟨by decide, by decide, by decide, rfl, by decide, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨hnd, hpos, h1, hlen, hx, hy, hxy⟩ := ih
    have hs := Nat.sInf_mem (adm_nonempty (f k) hy hxy)
    rw [f_succ]
    set m := sInf {m : ℕ | m ∉ f k ∧ IsPrimePow (Nat.gcd ((f k).getD 1 0) m) ∧
      Nat.gcd ((f k).getD 0 0) m = 1} with hm
    obtain ⟨hmL, _, hmx⟩ := hs
    have hm2 : 2 ≤ m := by
      rcases Nat.lt_or_ge m 2 with h | h
      · exfalso
        interval_cases m
        · rw [Nat.gcd_zero_right] at hmx
          omega
        · exact hmL h1
      · exact h
    refine ⟨List.nodup_cons.mpr ⟨hmL, hnd⟩, ?_, List.mem_cons_of_mem _ h1, ?_, ?_, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · omega
      · exact hpos z hz
    · rw [List.length_cons, hlen]
    · simpa using hm2
    · simpa using hx
    · simp only [List.getD_cons_zero, List.getD_cons_succ]
      rw [Nat.gcd_comm]
      exact hmx

def v (i : ℕ) : ℕ := match i with
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | k+3 => (f (k+1)).headD 0

def rule (x y m : ℕ) : Prop := IsPrimePow (Nat.gcd x m) ∧ y.Coprime m

def unused (n m : ℕ) : Prop := ∀ i < n, v i ≠ m

theorem history (k : ℕ) : (f k).reverse=(List.range (k+3)).map v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [f_succ,List.reverse_cons,ih,show k+1+3=(k+3)+1 by omega,(List.range_succ : List.range (k+3+1) = _),List.map_append]
    rfl

theorem original (i : ℕ) : a (i+1)=v i := by
  unfold a
  rw [history,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp;omega)]
  simp

theorem earlier (k m : ℕ) : m ∉ f k ↔ unused (k+3) m := by
  have eq : m ∈ f k ↔ ∃ i < k+3,v i=m := by
    rw [←List.mem_reverse,history,List.mem_map];simp only [List.mem_range]
  unfold unused
  rw [eq];push Not;rfl

theorem shape (k : ℕ) : ∃ l,f k=v (k+2)::v (k+1)::l := by
  induction k with
  | zero => exact ⟨[1],rfl⟩
  | succ k ih =>
    obtain ⟨l,hl⟩:=ih
    exact ⟨v (k+1)::l,by change v (k+3)::f k = v (k+3)::v (k+2)::v (k+1)::l;rw [hl]⟩

theorem greedy (k : ℕ) : (rule (v (k+1)) (v (k+2)) (v (k+3)) ∧ unused (k+3) (v (k+3))) ∧
    ∀ m,rule (v (k+1)) (v (k+2)) m → unused (k+3) m → v (k+3) ≤ m := by
  let S := {m : ℕ | m ∉ f k ∧ IsPrimePow (Nat.gcd ((f k).getD 1 0) m) ∧ Nat.gcd ((f k).getD 0 0) m=1}
  have h : S.Nonempty:=adm_nonempty _ (inv k).2.2.2.2.2.1 (inv k).2.2.2.2.2.2
  have eq : v (k+3)=sInf S := rfl
  have ef (m : ℕ) : m ∈ S ↔ unused (k+3) m ∧ rule (v (k+1)) (v (k+2)) m := by
    change (_ ∧ _ ∧ _) ↔ _
    rw [earlier]
    obtain ⟨l,hl⟩:=shape k
    rw [hl];rfl
  have hx := (ef _).mp (Nat.sInf_mem h)
  rw [eq]
  exact ⟨⟨hx.2,hx.1⟩,fun m r u => Nat.sInf_le ((ef _).mpr ⟨u,r⟩)⟩

theorem positive (i : ℕ) : 0<v i := by
  have h : v i ∈ f i := by rw [←List.mem_reverse,history,List.mem_map];exact ⟨i,List.mem_range.mpr (by omega),rfl⟩
  exact (inv i).2.1 _ h

theorem adjacent (i : ℕ) : (v i).Coprime (v (i+1)) := by
  rcases i with _|i
  · decide
  rcases i with _|i
  · decide
  exact (greedy i).1.1.2

theorem v_inj : Function.Injective v := by
  intro i j h
  let k:=max i j
  have nd := List.nodup_reverse.mpr (inv k).1
  rw [history,List.nodup_map_iff_inj_on List.nodup_range] at nd
  exact nd i (List.mem_range.mpr (by dsimp [k];omega)) j (List.mem_range.mpr (by dsimp [k];omega)) h

theorem large (B : ℕ) : ∃ K, ∀ n ≥ K, B < v n := by
  induction B with
  | zero => exact ⟨0,fun i _ => positive i⟩
  | succ B ih =>
    obtain ⟨K,hK⟩ := ih
    rcases Classical.em (∃ j ≥ K,v j=B+1) with h|h
    · obtain ⟨j,hj,eq⟩ := h
      refine ⟨j+1,?_⟩
      intro i hi
      have ne : v i ≠ v j := fun e => (by omega : i ≠ j) (v_inj e)
      have := hK i (by omega)
      omega
    · refine ⟨K,fun i hi => ?_⟩
      have ne : v i ≠ B+1 := fun e => h ⟨i,hi,e⟩
      have := hK i hi
      omega

theorem multiple_rule {r x y z : ℕ} (hr : r.Prime) (hd : r ∣ x)
    (xy : x.Coprime y) (zx : z.Coprime x) (zy : z.Coprime y) : rule x y (z*r) := by
  refine ⟨?_,zy.symm.mul_right ((xy.coprime_dvd_left hd).symm)⟩
  rw [Nat.gcd_comm,Nat.gcd_mul_of_coprime_of_dvd zx hd];exact hr.isPrimePow

theorem common (k : ℕ) : ∃ r : ℕ,r.Prime ∧ r ∣ v (k+1) ∧ r ∣ v (k+3) :=
  Nat.Prime.not_coprime_iff_dvd.mp (greedy k).1.1.1.ne_one


end
end Entry

namespace Entry
open OMA.S_oeis_a256224

-- Adapted from @jh005479-sudo #162630
theorem large_prime_divisor (B : ℕ) : ∃ p ≥ B,p.Prime ∧ ∃ i,p ∣ v i := by
  by_contra! h
  obtain ⟨q,hq,primeq⟩:=Nat.exists_infinite_primes B
  have never (i) := h q hq primeq i
  obtain ⟨k,hk⟩:=large (q*q)
  obtain ⟨r,hr,rx,rz⟩:=common k
  have lt : r<q := by by_contra! hn; exact h r (by omega) hr _ rx
  have elig:=multiple_rule hr rx (adjacent (k+1)) (primeq.coprime_iff_not_dvd.mpr (never _))
    (primeq.coprime_iff_not_dvd.mpr (never _))
  have b:=(greedy k).2 _ elig (fun i _ eq => never i (eq ▸ dvd_mul_right q r))
  have b' := Nat.mul_le_mul_left q lt.le
  have z:=hk (k+3) (by omega)
  omega

theorem first_birth {q k : ℕ} (hq : q.Prime) (first : ∀ i < k+3,¬q ∣ v i) (born : q ∣ v (k+3)) :
    ∃ r,r.Prime ∧ r ∣ v (k+1) ∧ v (k+3)=q*r := by
  obtain ⟨r,hr,rx,rz⟩:=common k
  have qx := first (k+1) (by omega)
  have qy := first (k+2) (by omega)
  have b := (greedy k).2 _ (multiple_rule hr rx (adjacent (k+1))
    (hq.coprime_iff_not_dvd.mpr qx) (hq.coprime_iff_not_dvd.mpr qy))
    (fun i hi eq => first i hi (eq ▸ dvd_mul_right q r))
  have co : q.Coprime r := hq.coprime_iff_not_dvd.mpr (fun d => qx (d.trans rx))
  exact ⟨r,hr,rx,le_antisymm b (Nat.le_of_dvd (positive (k+3)) (co.mul_dvd_of_dvd_of_dvd born rz))⟩

theorem recurs {p : ℕ} (hp : p.Prime) (u : ℕ) : ∃ n ≥ u,p ∣ v n := by
  classical
  by_contra! late
  let M:=(Finset.range (u+3)).sup v
  let d:=p^(M+1)
  have big : M<d := by dsimp [d];exact Nat.lt_trans (by omega : M<M+1) (Nat.lt_pow_self hp.one_lt)
  have pd : p ∣ d := dvd_pow_self _ (by omega : M+1≠0)
  obtain ⟨q,hq,primeq,hit⟩:=large_prime_divisor (d+1)
  let j:=Nat.find hit
  have hj : q ∣ v j:=Nat.find_spec hit
  have earlierq : ∀ i < j,¬q ∣ v i:=fun i hi => Nat.find_min hit hi
  have range : u+3 ≤ j := by
    by_contra! lo
    have b : v j ≤ M := Finset.le_sup (Finset.mem_range.mpr lo)
    have c:=Nat.le_of_dvd (positive j) hj
    omega
  obtain ⟨k,hk⟩ : ∃ k,j=k+3 := ⟨j-3,by omega⟩
  rw [hk] at hj earlierq range
  obtain ⟨r,hr,rx,eq⟩:=first_birth primeq earlierq hj
  have dc (i : ℕ) (hi : u ≤ i) : d.Coprime (v i) := (hp.coprime_iff_not_dvd.mpr (late i hi)).pow_left _
  have elig:=multiple_rule hr rx (adjacent (k+1)) (dc _ (by omega)) (dc _ (by omega))
  have un : unused (k+3) (d*r) := by
    intro i _ e
    by_cases lo : i<u
    · have b : v i ≤ M := Finset.le_sup (Finset.mem_range.mpr (by omega))
      have c:=Nat.le_mul_of_pos_right d hr.pos
      omega
    · exact late i (by omega) (e ▸ pd.trans (dvd_mul_right d r))
  have bound := (greedy k).2 _ elig un
  rw [eq] at bound
  have c:=Nat.le_of_mul_le_mul_right bound hr.pos
  omega

theorem prime_power_hit {p : ℕ} (hp : p.Prime) (e : ℕ) : ∃ n,v n=p^e := by
  by_cases e0 : e=0
  · exact ⟨0,by simp [e0,v]⟩
  by_contra! missing
  obtain ⟨K,hK⟩:=large (p^e)
  obtain ⟨i,hi,hpdiv⟩:=recurs hp (K+1)
  obtain ⟨k,rfl⟩ : ∃ k,i=k+1:=⟨i-1,by omega⟩
  have xy:=adjacent (k+1)
  have py := xy.coprime_dvd_left hpdiv
  have dd := Nat.dvd_gcd hpdiv (dvd_pow_self p e0)
  have nz : Nat.gcd (v (k+1)) (p^e) ≠ 1 := fun h => hp.not_dvd_one (h ▸ dd)
  have pp:= (hp.isPrimePow.pow e0).dvd (Nat.gcd_dvd_right (v (k+1)) (p^e)) nz
  have b:=(greedy k).2 (p^e) ⟨pp,py.symm.pow_right e⟩ (fun i _ => missing i)
  exact (hK (k+3) (by omega)).not_ge b

theorem pure_late (p : ℕ) (hp : p.Prime) (K : ℕ) : ∃ n ≥ K,∃ e>0,v n=p^e := by
  let M:=(Finset.range K).sup v
  obtain ⟨i,hi⟩:=prime_power_hit hp (M+1)
  refine ⟨i,?_,M+1,by omega,hi⟩
  by_contra! lo
  have b : v i ≤ M:=Finset.le_sup (Finset.mem_range.mpr lo)
  have g:=Nat.lt_pow_self (n:=M+1) hp.one_lt
  omega


#print axioms pure_late
end Entry

namespace Entry
open OMA.S_oeis_a256224

-- Adapted from @jh005479-sudo #162630
theorem pure_gcd {p q x e d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (he : e≠0) (hit : p ∣ x) (miss : ¬q ∣ x) : IsPrimePow (Nat.gcd x (p^e*q^d)) := by
  let g:=Nat.gcd x (p^e*q^d)
  have gx : g ∣ x:=Nat.gcd_dvd_left _ _
  have gm : g ∣ p^e*q^d:=Nat.gcd_dvd_right _ _
  have pg : p ∣ g:=Nat.dvd_gcd hit ((dvd_pow_self p he).trans (dvd_mul_right _ _))
  have cg : g.Coprime (q^d) := ((hq.coprime_iff_not_dvd.mpr miss).symm.coprime_dvd_left gx).pow_right _
  exact (hp.isPrimePow.pow he).dvd (cg.dvd_of_dvd_mul_right gm) (fun h => hp.not_dvd_one (h ▸ pg))

theorem two_prime_hit {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (e d : ℕ) : ∃ n,v n=p^e*q^d := by
  by_cases same : p=q
  · subst q;rw [←pow_add];exact prime_power_hit hp _
  by_cases he : e=0
  · simpa [he] using prime_power_hit hq d
  by_cases hd : d=0
  · simpa [hd] using prime_power_hit hp e
  by_contra! absent
  obtain ⟨K,hK⟩:=large (p^e*q^d)
  let single (i : ℕ):= (p ∣ v i ∧ ¬q ∣ v i) ∨ (q ∣ v i ∧ ¬p ∣ v i)
  have propagate (i : ℕ) (hi : K+1 ≤ i) (h : single i) : single (i+1) := by
    obtain ⟨k,rfl⟩ : ∃ k,i=k+1:=⟨i-1,by omega⟩
    have xy:=adjacent (k+1)
    have gm : IsPrimePow (Nat.gcd (v (k+1)) (p^e*q^d)) := by
      rcases h with h|h
      · exact pure_gcd hp hq he h.1 h.2
      · rw [Nat.mul_comm];exact pure_gcd hq hp hd h.1 h.2
    have cover : p ∣ v (k+2) ∨ q ∣ v (k+2) := by
      by_contra! no
      have co:=((hp.coprime_iff_not_dvd.mpr no.1).symm.pow_right e).mul_right
        ((hq.coprime_iff_not_dvd.mpr no.2).symm.pow_right d)
      have a:=(greedy k).2 _ ⟨gm,co⟩ (fun i _ => absent i)
      exact (hK (k+3) (by omega)).not_ge a
    rcases h with h|h
    · have py:= hp.coprime_iff_not_dvd.mp (xy.coprime_dvd_left h.1)
      exact Or.inr ⟨cover.resolve_left py,py⟩
    · have qy:= hq.coprime_iff_not_dvd.mp (xy.coprime_dvd_left h.1)
      exact Or.inl ⟨cover.resolve_right qy,qy⟩
  obtain ⟨i,hi,k,hk,eq⟩:=pure_late p hp (K+1)
  have seed : single i := Or.inl ⟨eq ▸ dvd_pow_self p hk.ne',fun z => same ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow (eq ▸ z))).symm⟩
  have stays (j : ℕ) (le : i ≤ j) : single j := by
    induction j,le using Nat.le_induction with
    | base => exact seed
    | succ j hj ih => exact propagate j (by omega) ih
  obtain ⟨r,hr,prime⟩:=Nat.exists_infinite_primes (max p q+1)
  obtain ⟨j,hj,l,hl,eqr⟩:=pure_late r prime i
  rcases stays j hj with a|a
  · have same' := (Nat.prime_dvd_prime_iff_eq hp prime).mp (hp.dvd_of_dvd_pow (eqr ▸ a.1))
    omega
  · have same' := (Nat.prime_dvd_prime_iff_eq hq prime).mp (hq.dvd_of_dvd_pow (eqr ▸ a.1))
    omega

theorem two_support (m : ℕ) (hm : 0 < m) (small : m.primeFactors.card ≤ 2) : ∃ n,v n=m := by
  have product := Nat.prod_primeFactors_pow_factorization hm.ne'
  rcases Nat.eq_zero_or_pos m.primeFactors.card with z|z
  · rw [Finset.card_eq_zero.mp z] at product
    exact ⟨0,by simpa [v] using product.symm⟩
  by_cases one : m.primeFactors.card=1
  · obtain ⟨p,sp⟩:=Finset.card_eq_one.mp one
    have hp:=Nat.prime_of_mem_primeFactors (show p∈m.primeFactors by simp [sp])
    rw [sp,Finset.prod_singleton] at product
    simpa only [←product] using prime_power_hit hp (m.factorization p)
  · obtain ⟨p,q,pq,sp⟩:=Finset.card_eq_two.mp (show m.primeFactors.card=2 by omega)
    have hp:=Nat.prime_of_mem_primeFactors (show p∈m.primeFactors by simp [sp])
    have hq:=Nat.prime_of_mem_primeFactors (show q∈m.primeFactors by simp [sp])
    rw [sp,Finset.prod_pair pq] at product
    simpa only [←product] using two_prime_hit hp hq (m.factorization p) (m.factorization q)


#print axioms two_support
end Entry

namespace Entry

theorem delayed {k p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hx : p ∣ v (k+1)) (h : v (k+3) = q*p) (hu : unused (k+5) q)
    (hz : v (k+5) ≠ q) :
    v (k+5) < q ∧ p ∣ v (k+5) ∧
    ∃ r : ℕ, r.Prime ∧ r ≠ p ∧ r ∣ v (k+5) ∧
      (r ∣ v (k+1) ∨ r ∣ v (k+2)) := by
  have pq : q ∣ v (k+3) := h ▸ dvd_mul_right q p
  have qelig : rule (v (k+3)) (v (k+4)) q := by
    refine ⟨?_, ((adjacent (k+3)).coprime_dvd_left pq).symm⟩
    rw [Nat.gcd_eq_right pq]; exact hq.isPrimePow
  have lt : v (k+5) < q := lt_of_le_of_ne ((greedy (k+2)).2 q qelig hu) hz
  have pd : p ∣ v (k+5) := by
    obtain ⟨r, hr, hr1, hr2⟩ := common (k+2)
    change r ∣ v (k+3) at hr1
    rw [h] at hr1
    rcases hr.dvd_mul.mp hr1 with hq'|hp'
    · have eq := (Nat.prime_dvd_prime_iff_eq hr hq).mp hq'
      subst r
      exact False.elim (lt.not_ge (Nat.le_of_dvd (positive _) hr2))
    · rw [← (Nat.prime_dvd_prime_iff_eq hr hp).mp hp']; exact hr2
  refine ⟨lt,pd,?_⟩
  have bad : ¬ rule (v (k+1)) (v (k+2)) (v (k+5)) := by
    intro good
    have le := (greedy k).2 _ good (fun i hi eq => (by omega : i ≠ k+5) (v_inj eq))
    rw [h] at le
    have := Nat.le_mul_of_pos_right q hp.pos
    omega
  by_cases cop : (v (k+2)).Coprime (v (k+5))
  · let g := Nat.gcd (v (k+1)) (v (k+5))
    have pg : p ∣ g := Nat.dvd_gcd hx pd
    have gpos : 0 < g := Nat.gcd_pos_of_pos_left _ (positive _)
    have ng : ¬IsPrimePow g := fun e => bad ⟨e,cop⟩
    have aux : ∃ r ∈ g.primeFactors, r ≠ p := by
      by_contra! hpr
      have uni : g.primeFactors = {p} := by
        ext r
        simp only [Finset.mem_singleton]
        exact ⟨hpr r, fun e => e.symm ▸ Nat.mem_primeFactors.mpr ⟨hp,pg,gpos.ne'⟩⟩
      exact ng (isPrimePow_iff_card_primeFactors_eq_one.mpr (by rw [uni]; simp))
    obtain ⟨r,hr,rp⟩ := aux
    obtain ⟨pr,dvd,_⟩ := Nat.mem_primeFactors.mp hr
    exact ⟨r,pr,rp,dvd.trans (Nat.gcd_dvd_right _ _),Or.inl (dvd.trans (Nat.gcd_dvd_left _ _))⟩
  · obtain ⟨r,hr,d,e⟩ := Nat.Prime.not_coprime_iff_dvd.mp cop
    exact ⟨r,hr,fun eq => hp.not_dvd_one ((adjacent (k+1) : Nat.gcd _ _ = 1) ▸
      Nat.dvd_gcd hx (eq ▸ d)),e,Or.inr d⟩

#print axioms delayed
end Entry

namespace Entry

theorem outside {m k : ℕ} (miss : ∀ i, v i ≠ m)
    (div : m ∣ v (k+3)) :
    (v (k+1)).Coprime m ∧ (v (k+2)).Coprime m ∧ (v (k+4)).Coprime m := by
  have y := (adjacent (k+2)).coprime_dvd_right div
  have w := ((adjacent (k+3)).coprime_dvd_left div).symm
  refine ⟨?_, y,w⟩
  by_contra ng
  have pp := (greedy k).1.1.1
  have sub : Nat.gcd (v (k+1)) m ∣ Nat.gcd (v (k+1)) (v (k+3)) :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans div)
  have le := (greedy k).2 _ ⟨pp.dvd sub ng,y⟩ (fun i _ => miss i)
  exact miss _ (le_antisymm le (Nat.le_of_dvd (positive _) div))

theorem forced {m k p : ℕ} (hp : p.Prime) (px : p ∣ v (k+1))
    (x : (v (k+1)).Coprime m) (y : (v (k+2)).Coprime m)
    {e : ℕ} (gt : m^e*p < v (k+3)) : ∃ i < k+3, v i = m^e*p := by
  by_contra! h
  exact gt.not_ge ((greedy k).2 _ (multiple_rule hp px (adjacent _)
    (x.symm.pow_left e) (y.symm.pow_left e)) h)

theorem index_aux {i m e p : ℕ} (hm : 1 < m) (hp : p.Prime)
    (he : e ≠ 0) (hit : v i = m^e*p) : 3 ≤ i := by
  have lo : 2 ≤ m^e := Nat.one_lt_pow he hm
  have big := Nat.mul_le_mul lo hp.two_le
  by_contra! h
  interval_cases i <;> simp [v] at hit <;> omega

theorem trigger {m k e p : ℕ} (miss : ∀ i, v i ≠ m)
    (hp : p.Prime) (he : e ≠ 0) (hit : v (k+3) = m^e*p) :
    p ∣ v (k+1) ∧ (v (k+1)).Coprime m ∧ (v (k+2)).Coprime m ∧ (v (k+4)).Coprime m := by
  have div : m ∣ v (k+3) := by
    rw [hit]; exact (dvd_pow_self m he).trans (dvd_mul_right _ _)
  have hz := outside miss div
  obtain ⟨r, hr, d, g⟩ := common k
  rw [hit] at g
  rcases hr.dvd_mul.mp g with rm|rp
  · exact False.elim (hr.not_dvd_one ((hz.1 : Nat.gcd _ _ = 1) ▸
      Nat.dvd_gcd d (hr.dvd_of_dvd_pow rm)))
  · exact ⟨(Nat.prime_dvd_prime_iff_eq hr hp).mp rp ▸ d,hz⟩

theorem ordered {m i e f p : ℕ} (hm : 1 < m) (miss : ∀ i, v i ≠ m)
    (hp : p.Prime) (lt : e < f) (hit : v i = m^f*p) :
    ∃ j < i, v j = m^e*p := by
  have hi := index_aux hm hp (by omega : f ≠ 0) hit
  obtain ⟨k,rfl⟩ : ∃ k, i = k+3 := ⟨i-3,by omega⟩
  obtain ⟨px,x,y,_⟩ := trigger miss hp (by omega : f ≠ 0) hit
  apply forced hp px x y
  rw [hit]
  exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hm lt) hp.pos

#print axioms ordered
end Entry

namespace Entry

theorem gap {m i j e f p : ℕ} (hm : 1 < m) (miss : ∀ i, v i ≠ m)
    (hp : p.Prime) (he : 0 < e) (lt : e < f)
    (a : v i = m^e*p) (b : v j = m^f*p) : i + 4 ≤ j := by
  obtain ⟨t,tj,ht⟩ := ordered hm miss hp lt b
  have ti := v_inj (ht.trans a.symm)
  have hj := index_aux hm hp (by omega : f ≠ 0) b
  obtain ⟨k,rfl⟩ : ∃ k, j = k+3 := ⟨j-3,by omega⟩
  obtain ⟨px,x,y,_⟩ := trigger miss hp (by omega : f ≠ 0) b
  have mi : m ∣ v i := by
    rw [a];exact (dvd_pow_self m he.ne').trans (dvd_mul_right _ _)
  have pi : p ∣ v i := by rw [a];exact dvd_mul_left _ _
  have hx : i ≠ k+1 := by
    intro eq
    rw [eq] at mi
    have one := (x.coprime_dvd_left mi : Nat.gcd m m = 1)
    change Nat.gcd m m = 1 at one
    rw [Nat.gcd_self] at one
    exact hm.ne' one
  have hy : i ≠ k+2 := by
    intro eq
    rw [eq] at mi
    have one := (y.coprime_dvd_left mi : Nat.gcd m m = 1)
    change Nat.gcd m m = 1 at one
    rw [Nat.gcd_self] at one
    exact hm.ne' one
  have hz : i ≠ k := by
    intro eq
    rw [eq] at pi
    exact hp.not_dvd_one ((adjacent k : Nat.gcd _ _ = 1) ▸ Nat.dvd_gcd pi px)
  omega

theorem distance {m i j e f p : ℕ} (hm : 1 < m) (miss : ∀ i, v i ≠ m)
    (hp : p.Prime) (he : 0 < e) (le : e ≤ f)
    (a : v i = m^e*p) (b : v j = m^f*p) : i + 4*(f-e) ≤ j := by
  induction f, le using Nat.le_induction generalizing j with
  | base =>
    have := v_inj (a.trans b.symm)
    omega
  | succ f h ih =>
    obtain ⟨k,_,c⟩ := ordered hm miss hp (Nat.lt_succ_self f) b
    have := gap hm miss hp (he.trans_le h) (Nat.lt_succ_self f) c b
    have := ih c
    omega
#print axioms distance
end Entry

namespace Entry

theorem exit {m : ℕ} (hm : 1 < m) (miss : ∀ i, v i ≠ m) (B : ℕ) :
    ∃ k ≥ B, ¬ (v (k+1)).Coprime m ∧
      2 ≤ (Nat.gcd (v (k+2)) m).primeFactors.card ∧
      (v (k+3)).Coprime m ∧
      ∃ t, t.Prime ∧ ¬ t ∣ m ∧ t ∣ v (k+1) ∧ t ∣ v (k+3) := by
  classical
  obtain ⟨K,late⟩ := large m
  obtain ⟨p,hp,pm⟩ := Nat.exists_prime_and_dvd (show m≠1 by omega)
  obtain ⟨i,hi,e,he,eq⟩ := pure_late p hp (max B K+3)
  have active : IsPrimePow (Nat.gcd (v i) m) := by
    rw [eq]
    have d := Nat.dvd_gcd (dvd_pow_self p he.ne') pm
    exact (hp.isPrimePow.pow he.ne').dvd (Nat.gcd_dvd_left _ _) (fun h => hp.not_dvd_one (h ▸ d))
  have no (s : ℕ) (hs : i ≤ s) (co : (v (s+1)).Coprime m) :
      ¬ IsPrimePow (Nat.gcd (v s) m) := by
    obtain ⟨k,rfl⟩ : ∃ k, s=k+1 := ⟨s-1,by omega⟩
    intro pp
    exact (late (k+3) (by omega)).not_ge
      ((greedy k).2 m ⟨pp,co⟩ (fun j _ => miss j))
  have stops : ∃ j ≥ i, (v j).Coprime m := by
    obtain ⟨r,hr,prime⟩ := Nat.exists_infinite_primes (m+1)
    obtain ⟨j,hj,e,_,z⟩ := pure_late r prime i
    refine ⟨j,hj,?_⟩
    rw [z]
    exact (prime.coprime_iff_not_dvd.mpr (fun d => (Nat.le_of_dvd
      (by omega : 0 < m) d).not_gt (by omega : m < r))).pow_left e
  let j := Nat.find stops
  have stop : i ≤ j ∧ (v j).Coprime m := Nat.find_spec stops
  have nco (l : ℕ) (il : i ≤ l) (lj : l < j) : ¬ (v l).Coprime m :=
    fun h => Nat.find_min stops lj ⟨il,h⟩
  have j0 : j ≠ i := fun h => active.ne_one (h ▸ stop.2 : (v i).Coprime m)
  have j1 : j ≠ i+1 := fun h => no i le_rfl (h ▸ stop.2) active
  obtain ⟨k, hk⟩ : ∃ k, j = k+3 := ⟨j-3,by omega⟩
  have z : (v (k+3)).Coprime m := hk ▸ stop.2
  obtain ⟨t,pt,tx,tz⟩ := common k
  refine ⟨k,by omega,nco _ (by omega) (by omega),?_,z,t,pt,
    pt.coprime_iff_not_dvd.mp (z.coprime_dvd_left tz),tx,tz⟩
  have h := nco (k+2) (by omega) (by omega)
  have h1 := mt isPrimePow_iff_card_primeFactors_eq_one.mpr (no (k+2) (by omega) z)
  have pos := Nat.gcd_pos_of_pos_left m (positive (k+2))
  obtain ⟨r,hr,d⟩ := Nat.exists_prime_and_dvd h
  have h2 := Finset.card_pos.mpr (show (Nat.gcd (v (k+2)) m).primeFactors.Nonempty from
    ⟨r, Nat.mem_primeFactors.mpr ⟨hr,d,pos.ne'⟩⟩)
  omega

#print axioms exit
end Entry

namespace Entry
open OMA.S_oeis_a256224

theorem triple {m : ℕ} (hm : 1 < m) (three : m.primeFactors.card = 3)
    (miss : ∀ i ≥ 1, a i ≠ m) (B : ℕ) :
    ∃ n > B,
      (Nat.gcd (a n) m).primeFactors.card = 1 ∧
      (Nat.gcd (a (n+1)) m).primeFactors.card = 2 ∧
      (Nat.gcd (a n) m).primeFactors ∪ (Nat.gcd (a (n+1)) m).primeFactors = m.primeFactors ∧
      (a (n+2)).Coprime m ∧
      ∃ t, t.Prime ∧ ¬ t ∣ m ∧ t ∣ a n ∧ t ∣ a (n+2) := by
  have missing (i : ℕ) : v i ≠ m := by rw [← original];exact miss _ (by omega)
  obtain ⟨k,le,hx,hy,hz,hp⟩ := exit hm missing B
  refine ⟨k+2,by omega,?_⟩
  rw [original,original,original]
  let X := (Nat.gcd (v (k+1)) m).primeFactors
  let Y := (Nat.gcd (v (k+2)) m).primeFactors
  have hX : X ⊆ m.primeFactors :=
    Nat.primeFactors_mono (Nat.gcd_dvd_right _ _) (by omega)
  have hY : Y ⊆ m.primeFactors :=
    Nat.primeFactors_mono (Nat.gcd_dvd_right _ _) (by omega)
  have dis : Disjoint X Y := (adjacent (k+1)).disjoint_primeFactors.mono
    (Nat.primeFactors_mono (Nat.gcd_dvd_left _ _) (positive _).ne')
    (Nat.primeFactors_mono (Nat.gcd_dvd_left _ _) (positive _).ne')
  obtain ⟨r, hr, d⟩ := Nat.exists_prime_and_dvd hx
  have pos : 0 < X.card := Finset.card_pos.mpr
    ⟨r, Nat.mem_primeFactors.mpr ⟨hr,d,(Nat.gcd_pos_of_pos_left m (positive _)).ne'⟩⟩
  have sub := Finset.union_subset hX hY
  have h := Finset.card_le_card sub
  have add := Finset.card_union_of_disjoint dis
  change 2 ≤ Y.card at hy
  exact ⟨show X.card = 1 by omega, show Y.card = 2 by omega,
    show X ∪ Y = m.primeFactors from Finset.eq_of_subset_of_card_le sub (by omega),hz,hp⟩

#print axioms triple
end Entry

namespace Entry

theorem cover {d p e k : ℕ} (hp : p.Prime) (miss : ∀ i, v i ≠ d*p^e)
    (dx : ¬ (v (k+1)).Coprime d) (dz : d ∣ v (k+3)) (big : d*p^e < v (k+3)) :
    p ∣ v (k+1)*v (k+2) := by
  by_contra h
  have xs := (hp.coprime_iff_not_dvd.mpr (fun f => h (f.trans (dvd_mul_right _ _)))).symm
  have ys := (hp.coprime_iff_not_dvd.mpr (fun f => h (f.trans (dvd_mul_left _ _)))).symm
  have gd := (Nat.gcd_dvd_left (v (k+1)) (d*p^e))
  have sub : Nat.gcd (v (k+1)) (d*p^e) ∣ Nat.gcd (v (k+1)) (v (k+3)) :=
    Nat.dvd_gcd gd ((((xs.pow_right e).coprime_dvd_left gd).dvd_of_dvd_mul_right
      (Nat.gcd_dvd_right _ _)).trans dz)
  have ne : Nat.gcd (v (k+1)) (d*p^e) ≠ 1 := fun eq =>
    dx ((show (v (k+1)).Coprime (d*p^e) from eq).coprime_dvd_right (dvd_mul_right _ _))
  have co := ((adjacent (k+2)).coprime_dvd_right dz).mul_right (ys.pow_right e)
  exact big.not_ge ((greedy k).2 _ ⟨(greedy k).1.1.1.dvd sub ne,co⟩ (fun i _ => miss i))

theorem cover_pow {d p e k t : ℕ} (hp : p.Prime) (miss : ∀ i, v i ≠ d*p^e)
    (ht : 0 < t) (z : v (k+3) = d^t) (big : d*p^e < d^t) :
    p ∣ v (k+1)*v (k+2) := by
  have dx : ¬ (v (k+1)).Coprime d := by
    intro co
    have cp := co.pow_right t
    rw [← z] at cp
    exact (greedy k).1.1.1.ne_one cp
  exact cover hp miss dx (by rw [z];exact dvd_pow_self _ ht.ne') (by rwa [z])

#print axioms cover_pow
end Entry

namespace Entry
open OMA.S_oeis_a256224

theorem strip {m p : ℕ} (hm : 1 < m) (hp : p ∈ m.primeFactors) :
    ∃ d e : ℕ, 0 < d ∧ m = d*p^e ∧ d.primeFactors = m.primeFactors.erase p := by
  have pm := (Nat.mem_primeFactors.mp hp).1
  let d := m / p ^ m.factorization p
  have eq : m = d*p^m.factorization p := by
    rw [Nat.mul_comm]; exact (Nat.ordProj_mul_ordCompl_eq_self m p).symm
  have pos : 0 < d := Nat.ordCompl_pos p (by omega : m ≠ 0)
  refine ⟨d,_,pos,eq,?_⟩
  ext q
  rw [Finset.mem_erase]
  constructor
  · intro h
    refine ⟨?_,Nat.primeFactors_mono (Nat.ordCompl_dvd m p) (by omega) h⟩
    intro heq
    subst q
    exact Nat.not_dvd_ordCompl pm (by omega : m ≠ 0) (Nat.dvd_of_mem_primeFactors h)
  · rintro ⟨ne,h⟩
    obtain ⟨pq,qd,_⟩ := Nat.mem_primeFactors.mp h
    apply Nat.mem_primeFactors.mpr
    refine ⟨pq,?_,pos.ne'⟩
    rw [eq] at qd
    exact (pq.dvd_mul.mp qd).resolve_right (fun g =>
      ne ((Nat.prime_dvd_prime_iff_eq pq pm).mp (pq.dvd_of_dvd_pow g)))

theorem face {m p : ℕ} (hm : 1 < m) (hp : p ∈ m.primeFactors)
    (card : m.primeFactors.card = 3) (miss : ∀ i ≥ 1, a i ≠ m) :
    ∃ d : ℕ, d.primeFactors = m.primeFactors.erase p ∧
      ∀ t : ℕ, m < t → ∃ j ≥ 2, a (j+2) = d^t ∧ p ∣ a j * a (j+1) := by
  obtain ⟨d,e,pos,eq,supp⟩ := strip hm hp
  have two : d.primeFactors.card = 2 := by rw [supp,Finset.card_erase_of_mem hp,card]
  have hd : 1 < d := by
    by_contra! h
    rw [show d = 1 by omega] at two
    simp at two
  refine ⟨d,supp,?_⟩
  intro t ht
  have big := Nat.lt_pow_self (n:=t) hd
  obtain ⟨i,hi⟩ := two_support (d^t) (Nat.pow_pos pos)
    (by rw [Nat.primeFactors_pow _ (by omega),two])
  have ilo : 3 ≤ i := by
    by_contra! h
    interval_cases i <;> simp [v] at hi <;> omega
  obtain ⟨k,rfl⟩ : ∃ k, i=k+3 := ⟨i-3,by omega⟩
  refine ⟨k+2,by omega,?_,?_⟩
  · rw [original]; exact hi
  rw [original,original]
  apply cover_pow (Nat.prime_of_mem_primeFactors hp) (e:=e) _ (by omega : 0 < t) hi
  · omega
  · intro j
    rw [← eq,← original]
    exact miss _ (by omega)
#print axioms face
end Entry

namespace Entry
open OMA.S_oeis_a256224

theorem same {x y d z : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hd : 0 < d) (hz : 0 < z) (supp : d.primeFactors = z.primeFactors)
    (r : rule x y z) : rule x y d := by
  constructor
  · rw [isPrimePow_iff_card_primeFactors_eq_one, Nat.primeFactors_gcd hx.ne' hd.ne', supp,
      ← Nat.primeFactors_gcd hx.ne' hz.ne']
    exact isPrimePow_iff_card_primeFactors_eq_one.mp r.1
  · rw [← Nat.disjoint_primeFactors hy.ne' hd.ne',supp]
    exact r.2.disjoint_primeFactors

theorem obstruction (bad : ¬ (∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m)) :
    ∃ S : Finset ℕ, 3 ≤ S.card ∧ (∀ p ∈ S, Nat.Prime p) ∧
      ∃ M : ℕ, ∀ p ∈ S, ∀ z : ℕ, M < z → z.primeFactors = S.erase p →
        ∃ j ≥ 2, a (j+2) = z ∧ p ∣ a j * a (j+1) := by
  classical
  let P (c : ℕ) := ∃ m : ℕ, 1 ≤ m ∧ m.primeFactors.card = c ∧ ∀ i, v i ≠ m
  have counter : ∃ c, P c := by
    push Not at bad
    obtain ⟨m,hm,h⟩ := bad
    exact ⟨_,m,hm,rfl,fun i => by rw [← original];exact h _ (by omega)⟩
  obtain ⟨m,hm,card,miss⟩ := Nat.find_spec counter
  have largeM : 3 ≤ m.primeFactors.card := by
    by_contra! h
    obtain ⟨i,hi⟩ := two_support m hm (by omega)
    exact miss i hi
  have gt : 1 < m := by
    by_contra! h
    rw [show m = 1 by omega] at largeM
    simp at largeM
  refine ⟨m.primeFactors, largeM, fun _ h => Nat.prime_of_mem_primeFactors h, m+3, ?_⟩
  intro p hp z hz supp
  obtain ⟨d,e,pos,eq,ds⟩ := strip gt hp
  have reach : ∃ i, v i = z := by
    by_contra! hn
    have low : z.primeFactors.card < Nat.find counter := by
      rw [supp, Finset.card_erase_of_mem hp];omega
    exact Nat.find_min counter low ⟨z,by omega,rfl,hn⟩
  obtain ⟨i,hi⟩ := reach
  have ilo : 3 ≤ i := by
    by_contra! h
    interval_cases i <;> simp [v] at hi <;> omega
  obtain ⟨k,rfl⟩ : ∃ k, i=k+3 := ⟨i-3,by omega⟩
  refine ⟨k+2,by omega,?_,?_⟩
  · rw [original]; exact hi
  rw [original,original]
  have rd := same (positive (k+1)) (positive (k+2)) pos (positive (k+3))
    (by rw [hi,ds,supp]) (greedy k).1.1
  by_contra no
  have pp := Nat.prime_of_mem_primeFactors hp
  have xs := (pp.coprime_iff_not_dvd.mpr (fun f => no (f.trans (dvd_mul_right _ _)))).symm
  have ys := (pp.coprime_iff_not_dvd.mpr (fun f => no (f.trans (dvd_mul_left _ _)))).symm
  have md : rule (v (k+1)) (v (k+2)) m := by
    rw [eq]
    refine ⟨?_,rd.2.mul_right (ys.pow_right e)⟩
    have gcdEq : Nat.gcd (v (k+1)) (d*p^e) = Nat.gcd (v (k+1)) d := by
      apply Nat.dvd_antisymm
      · have g := Nat.gcd_dvd_left (v (k+1)) (d*p^e)
        exact Nat.dvd_gcd g (((xs.pow_right e).coprime_dvd_left g).dvd_of_dvd_mul_right
          (Nat.gcd_dvd_right _ _))
      · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_right _ _))
    rw [gcdEq]
    exact rd.1
  have bound := (greedy k).2 m md (fun j _ => miss j)
  omega

#print axioms obstruction
end Entry
