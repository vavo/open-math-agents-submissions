import Mathlib.Order.Lattice.Nat
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Prod
-- Earlier Walk lemmas for A352920 and A109812. Statements by max-otc and Dugongue.
namespace OMA.S_oeis_a352920

/-- Lists of the first n+1 terms of A109812 (0-indexed list). Each new term is the smallest
positive integer not yet used that shares no 1-bits with the last term. -/
noncomputable def f : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => f n ++ [sInf {m : ℕ | 0 < m ∧ m ∉ f n ∧ m &&& (f n).getLastD 0 = 0}]

/-- A109812 with offset 1, and b 0 = 0 as convention. -/
noncomputable def b (n : ℕ) : ℕ := if n = 0 then 0 else (f (n - 1)).getD (n - 1) 0

end OMA.S_oeis_a352920

namespace Walk
open OMA.S_oeis_a352920

lemma len (n : ℕ) : (f n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [f,ih]

def ok (l : List ℕ) (m : ℕ) := 0 < m ∧ m ∉ l ∧ m &&& l.getLastD 0 = 0

lemma greedy (l : List ℕ) : ok l (sInf {m | ok l m}) := by
  let i := l.sum + l.getLastD 0
  have h : i < 2^i := Nat.lt_two_pow_self
  have hl : l.getLastD 0 < 2^i := by unfold i at *;omega
  have aux : ∀ l : List ℕ, ∀ x ∈ l, x ≤ l.sum := by
    intro w
    induction w with
    | nil => simp
    | cons a w ih =>
      intro x hx
      rw [List.sum_cons]
      rcases List.mem_cons.mp hx with e|e
      · omega
      · have := ih x e;omega
  have ha : 2^i ∉ l := by
    intro hh
    have := aux l _ hh
    unfold i at *
    omega
  refine Nat.sInf_mem (s:={m | ok l m}) ⟨2^i, Nat.two_pow_pos _, ha, ?_⟩
  have hh := Nat.and_lt_two_pow (2^i) hl
  rw [← Nat.mod_eq_of_lt hh,Nat.and_mod_two_pow,Nat.mod_self,Nat.zero_and]

lemma step (n : ℕ) : f (n+1) = f n ++ [b (n+2)] := by
  change f (n+1) = f n ++ [(f (n+1)).getD (n+1) 0]
  rw [f]
  simp [List.getD, len]

lemma last (n : ℕ) : (f n).getLastD 0 = b (n+1) := by
  cases n with
  | zero => rfl
  | succ n => rw [step];exact List.getLastD_concat

lemma next (n : ℕ) : b (n+2) = sInf {m | ok (f n) m} := by
  have he := step n
  rw [f] at he
  exact (List.singleton_inj.mp (List.append_cancel_left he)).symm
end Walk


namespace Walk
open OMA.S_oeis_a352920

lemma valid (n : ℕ) :
    0 < b (n+2) ∧ b (n+2) ∉ f n ∧ b (n+2) &&& b (n+1) = 0 := by
  rw [←last n,next]
  exact greedy (f n)

lemma least {n x : ℕ} (hp : 0 < x) (hm : x ∉ f n) (hd : x &&& b (n+1)=0) :
    b (n+2) ≤ x := by
  rw [next]
  apply Nat.sInf_le
  exact ⟨hp,hm,by rw [last];exact hd⟩

lemma mono {n m : ℕ} (h : n ≤ m) : ∀ x ∈ f n, x ∈ f m := by
  induction m, h using Nat.le_induction with
  | base => exact fun _ h => h
  | succ m _ ih =>
    intro x hx
    rw [step]
    exact List.mem_append.mpr (.inl (ih x hx))

lemma here (n : ℕ) : b (n+1) ∈ f n := by
  cases n with
  | zero => exact List.mem_singleton.mpr rfl
  | succ n => rw [step];simp [Nat.add_assoc]
lemma down {n x z : ℕ} (hx : x ∈ f n) (hz : 0 < z) (hs : z &&& x = z) :
    z ∈ f n := by
  have hle : z ≤ x := hs ▸ Nat.and_le_right (n:=z) (m:=x)
  induction n with
  | zero =>
    simp only [f,List.mem_singleton] at hx ⊢
    omega
  | succ n ih =>
    rw [step,List.mem_append,List.mem_singleton] at hx ⊢
    rcases hx with h|h
    · exact .inl (ih h)
    subst x
    by_cases hz' : z = b (n+2)
    · exact .inr hz'
    left
    by_contra hm
    have hd : z &&& b (n+1) = 0 := by
      rw [←hs,Nat.and_assoc,(valid n).2.2,Nat.and_zero]
    exact hz' (le_antisymm hle (least hz hm hd))

def inv (i x : ℕ) := (2^i-1) ^^^ x

lemma inv_low {i x : ℕ} (hx : x < 2^i) : inv i x < 2^i := by
  apply Nat.xor_lt_two_pow (by have := Nat.two_pow_pos i;omega) hx

lemma inv_disjoint {i x : ℕ} (hx : x < 2^i) : inv i x &&& x = 0 := by
  unfold inv
  rw [Nat.and_xor_distrib_right, Nat.and_comm (2^i-1), Nat.and_two_pow_sub_one_of_lt_two_pow hx,
    Nat.and_self,Nat.xor_self]

lemma inv_inv (i x : ℕ) : inv i (inv i x) = x := by
  unfold inv
  rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

lemma inv_max {i x y : ℕ} (hy : y < 2^i) (hd : y &&& x = 0) : y &&& inv i x = y := by
  unfold inv
  rw [Nat.and_xor_distrib_left,hd,Nat.xor_zero,Nat.and_two_pow_sub_one_of_lt_two_pow hy]
noncomputable def seen (n : ℕ) := insert 0 (f n).toFinset
lemma occurred {n x : ℕ} (hx : x ∈ f n) : ∃ k ≤ n, b (k+1) = x := by
  induction n with
  | zero =>
    simp [f] at hx
    exact ⟨0,le_rfl,hx.symm⟩
  | succ n ih =>
    rw [step,List.mem_append,List.mem_singleton] at hx
    rcases hx with h|h
    · obtain ⟨k,hk,e⟩ := ih h
      exact ⟨k,by omega,e⟩
    exact ⟨n+1,le_rfl,h.symm⟩
theorem origin : b 0 = 0 := rfl
theorem one : b 1 = 1 := rfl

theorem bp {j : ℕ} (hj : 0 < j) : 0 < b j := by
  match j with
  | 0 => omega
  | 1 => rw [one]; decide
  | _+2 => exact (valid _).1

theorem unique : Function.Injective b := by
  suffices hh : ∀ i j, i < j → b i ≠ b j by
    intro i j e
    rcases lt_trichotomy i j with l|l|l
    · exact False.elim (hh i j l e)
    · exact l
    · exact False.elim (hh j i l e.symm)
  intro i j h e
  cases i with
  | zero => have := bp h;rw [origin] at e;omega
  | succ i =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j by omega)
    rw [Nat.add_comm 2] at h e
    exact (valid j).2.1 (e ▸ mono (by omega : i ≤ j) _ (here i))

theorem dis (j : ℕ) : b j &&& b (j+1) = 0 := by
  cases j with
  | zero => simp [origin]
  | succ i => exact (Nat.and_comm ..).trans (valid i).2.2

end Walk
namespace OMA.S_oeis_a109812

/-- `[a(1), …, a(k+1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 =>
    let L := terms k
    L ++ [sInf {m : ℕ | 1 ≤ m ∧ m ∉ L ∧ m &&& L.getLast! = 0}]

/-- `a n` (offset `1`). -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).getD (n - 1) 0

open OMA.S_oeis_a352920 Walk
theorem coincide (k : ℕ) : terms k = f k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hn : f k ≠ [] := by
      intro he
      have := len k
      simp [he] at this
    simp only [terms, ih, f]
    cases he : f k with
    | nil => contradiction
    | cons x l => rfl

theorem agree {n : ℕ} (h : 0 < n) : a n = b n := by
  simp [a,b,coincide,Nat.ne_of_gt h]

#print axioms coincide
end OMA.S_oeis_a109812
open OMA.S_oeis_a352920 OMA.S_oeis_a109812 Finset
namespace Walk

def cap (i x q : ℕ) := inv i (x % 2^i) + 2^i*q

lemma cap_low (i x q : ℕ) : cap i x q % 2^i = inv i (x % 2^i) := by
  rw [cap,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (inv_low (Nat.mod_lt x (Nat.two_pow_pos i)))]

lemma cap_high (i x q : ℕ) : cap i x q / 2^i = q := by
  rw [cap,Nat.add_mul_div_left _ _ (Nat.two_pow_pos i),
    Nat.div_eq_of_lt (inv_low (Nat.mod_lt x (Nat.two_pow_pos i))),Nat.zero_add]

lemma cap_clear {i x q : ℕ} (h : q &&& (x / 2^i) = 0) : cap i x q &&& x = 0 := by
  have e := Nat.mod_add_div (cap i x q &&& x) (2^i)
  rw [Nat.and_mod_two_pow,Nat.and_div_two_pow,cap_low,cap_high,h,
    inv_disjoint (Nat.mod_lt x (Nat.two_pow_pos i)),Nat.mul_zero,Nat.add_zero] at e
  exact e.symm

lemma cap_subset {i x y : ℕ} (h : y &&& x = 0) :
    y &&& cap i x (y / 2^i) = y := by
  have e := Nat.mod_add_div (y &&& cap i x (y / 2^i)) (2^i)
  have he : y % 2^i &&& x % 2^i = 0 := by rw [← Nat.and_mod_two_pow,h,Nat.zero_mod]
  rw [Nat.and_mod_two_pow,Nat.and_div_two_pow,cap_low,cap_high,Nat.and_self,
    inv_max (Nat.mod_lt y (Nat.two_pow_pos i)) he] at e
  exact e.symm.trans (Nat.mod_add_div y (2^i))

theorem flow {i n q : ℕ} :
    q ≤ b (n+2) / 2^i ↔ ∀ h < q, h &&& (b (n+1) / 2^i) = 0 →
      cap i (b (n+1)) h ∈ seen n := by
  constructor
  · intro hn h hh hc
    by_contra he
    rw [seen,mem_insert,List.mem_toFinset,not_or] at he
    have hu := least (Nat.pos_of_ne_zero he.1) he.2 (cap_clear hc)
    have hv : b (n+2) / 2^i ≤ cap i (b (n+1)) h / 2^i := Nat.div_le_div_right hu
    rw [cap_high] at hv
    omega
  · intro hv
    by_contra! h
    obtain ⟨hp,hm,hd⟩ := valid n
    have hc := hv _ h (by rw [← Nat.and_div_two_pow,hd,Nat.zero_div])
    rw [seen,mem_insert,List.mem_toFinset] at hc
    have hs := cap_subset (i:=i) hd
    rcases hc with e|e
    · rw [e,Nat.and_zero] at hs;omega
    exact hm (down e hp hs)

#print axioms flow
end Walk
open OMA.S_oeis_a352920 Finset
namespace Walk

noncomputable section
def hits (N i q : ℕ) := (range (N+1)).filter fun j => b (j+2) / 2^i = q
def returns (N i : ℕ) := (range (N+1)).filter fun j =>
  2^i ≤ b (j+1) ∧ cap i (b (j+1)) 0 ∈ seen j
def exactLow (N i q : ℕ) := (range (N+1)).filter fun j =>
  b (j+1) < 2^i ∧ (∀ h < q, cap i (b (j+1)) h ∈ seen N) ∧
    cap i (b (j+1)) q ∉ seen N
end

lemma cap_flip {x i : ℕ} (hx : x < 2^i) (q : ℕ) :
    cap i (cap i x q) 0 = x := by
  unfold cap
  rw [Nat.mul_zero,Nat.add_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (inv_low hx),inv_inv]

theorem mixed (N i q : ℕ) (hq : 0 < q) :
    (hits N i q).card ≤ (exactLow N i q).card + (returns N i).card := by
  let G := exactLow N i q ∪ returns N i
  have put : ∀ j ∈ hits N i q, ∃ t ∈ G,
      (b (t+1) / 2^i = q → cap i (b (t+1)) 0 = b (j+1)) ∧
      (b (t+1) / 2^i ≠ q → t = j) := by
    intro j hj
    obtain ⟨hj,e⟩ := mem_filter.mp hj
    have gate := flow.mp e.ge
    have diff : b (j+1) / 2^i ≠ q := by
      intro same
      have he := dis (j+1)
      have g : (b (j+1) &&& b (j+2)) / 2^i = 0 := by rw [he,Nat.zero_div]
      rw [Nat.and_div_two_pow,same,e,Nat.and_self] at g
      omega
    by_cases low : b (j+1) < 2^i
    · have ls : ∀ h < q, cap i (b (j+1)) h ∈ seen j := by
        intro h hh
        exact gate h hh (by rw [Nat.div_eq_of_lt low,Nat.and_zero])
      by_cases hx : cap i (b (j+1)) q ∈ seen N
      · have nz : cap i (b (j+1)) q ≠ 0 := by
          intro hz
          have eq := cap_high i (b (j+1)) q
          rw [hz,Nat.zero_div] at eq
          omega
        rw [seen,mem_insert,List.mem_toFinset] at hx
        obtain ⟨t,ht,et⟩ := occurred (hx.resolve_left nz)
        have later : j < t := by
          by_contra! rev
          have em : cap i (b (j+1)) q ∈ f j :=
            mono rev _ (et ▸ here t)
          have clear := (valid j).2.2
          have sub := cap_subset (i:=i) clear
          rw [e] at sub
          exact (valid j).2.1 (down em (valid j).1 sub)
        have flip : cap i (b (t+1)) 0 = b (j+1) := by rw [et, cap_flip low]
        have rank : b (t+1) / 2^i = q := by rw [et,cap_high]
        refine ⟨t,mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega),?_,?_⟩),
          fun _ => flip,fun ne => (ne rank).elim⟩
        · by_contra! l
          rw [Nat.div_eq_of_lt l] at rank
          omega
        · rw [flip,seen]
          exact mem_insert_of_mem (List.mem_toFinset.mpr (mono later.le _ (here j)))
      · refine ⟨j,mem_union_left _ (mem_filter.mpr ⟨hj,low,?_,hx⟩),
          fun e => (diff e).elim,fun _ => rfl⟩
        intro h hh
        have a := ls h hh
        rw [seen,mem_insert,List.mem_toFinset] at a ⊢
        exact a.imp_right (mono (Nat.le_of_lt_succ (mem_range.mp hj)) _)
    · refine ⟨j,mem_union_right _ (mem_filter.mpr ⟨hj,le_of_not_gt low,?_⟩),
        fun e => (diff e).elim,fun _ => rfl⟩
      exact gate 0 hq (Nat.zero_and _)
  choose! map hm he using put
  apply le_trans _ (card_union_le _ _)
  refine card_le_card_of_injOn map hm ?_
  intro x hx y hy eq
  have h := he x hx
  rw [eq] at h
  by_cases p : b (map y+1) / 2^i = q
  · exact Nat.succ.inj (unique ((h.1 p).symm.trans ((he y hy).1 p)))
  · exact (h.2 p).symm.trans ((he y hy).2 p)
end Walk
#print axioms Walk.mixed
