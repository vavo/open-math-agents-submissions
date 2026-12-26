import Support
import Record

namespace OMA.R_oeis_a348846_R2
open OMA.S_oeis_a348846 MarkRecord MarkRecord.Event

variable {p i n : ℕ}

theorem prime_start (hp : p.Prime) (ho : p%2=1) :
    a p = p ∧ targetAt p = 2*p := by
  classical
  have f : a p = p := by
    simpa using odd_multiples_below_square hp ho (t:=1) (by decide) hp.one_le (by decide)
  exact ⟨f, by simp [targetAt, chosenIndex, hp, f]⟩

theorem origin (hp : p.Prime) (ho : p%2=1) (hn : 1 < n)
    (tag : greatestPrimeFactor n=p) (hit : targetAt i = n) :
    greatestPrimeFactor (a i)=p ∧ p ∣ i := by
  have h : greatestPrimeFactor (a i) = p := by
    rcases tagged_hit hp ho hn tag (a_dvd i) hit with rfl|h
    · rw [(prime_start hp ho).1,gpf_prime _ hp]
    · exact h
  exact ⟨h,(h ▸ gpf_dvd (a i) : p ∣ a i).trans (a_dvd i)⟩

theorem earlier_hit (hi : i ≤ n) (seen : before i n ≠ none) :
    ∃ r, 2 ≤ r ∧ r < i ∧ targetAt r = n := by
  induction i with
  | zero => exact (seen rfl).elim
  | succ i ih =>
    by_cases active : 2 ≤ i
    · by_cases eq : targetAt i = n
      · exact ⟨i,active,by omega,eq⟩
      rw [next_table active, Function.update_of_ne (Ne.symm eq), recordedAt,
        Function.update_of_ne (show n ≠ i by omega)] at seen
      obtain ⟨r,h,l,e⟩ := ih (by omega) seen
      exact ⟨r,h,by omega,e⟩
    · rw [before,if_neg active] at seen
      obtain ⟨r,h,l,e⟩ := ih (by omega) seen
      exact ⟨r,h,by omega,e⟩

theorem fresh_record (hp : p.Prime) (ho : p%2=1) (hi : 2 ≤ i)
    (hn : 1 < n) (tag : greatestPrimeFactor n=p) (hit : targetAt i = n) :
    recordedAt i n = none := by
  classical
  obtain ⟨src,dv⟩ := origin hp ho hn tag hit
  by_cases ip : i.Prime
  · have eq := (Nat.prime_dvd_prime_iff_eq hp ip).mp dv
    subst i
    rw [(prime_start hp ho).2] at hit
    apply record_empty_of_other (by omega)
    by_contra occ
    obtain ⟨r,hr,lt,e⟩ := earlier_hit (by omega : p ≤ n) occ
    exact (Nat.not_le.mpr lt) (Nat.le_of_dvd (by omega) (origin hp ho hn tag e).2)
  have pow : ¬ ∃ k : ℕ, a i = 2^k := by
    rintro ⟨k,e⟩
    have d : p ∣ a i := src ▸ gpf_dvd (a i)
    rw [e] at d
    exact odd_prime_does_not_divide_two hp ho (hp.dvd_of_dvd_pow d)
  unfold targetAt chosenIndex at hit
  rw [if_neg ip, if_neg pow] at hit
  exact (from_sInf (by omega : 0 < n) hit).2.2.2

theorem fresh_hit (hp : p.Prime) (ho : p%2=1) (hi : 2 ≤ i)
    (hn : 1 < n) (tag : greatestPrimeFactor n=p) (hit : targetAt i = n) :
    before i n = none := empty_before_record (fresh_record hp ho hi hn tag hit)

theorem forward (hp : p.Prime) (ho : p%2=1) (hi : 2 ≤ i)
    (hn : 1 < n) (tag : greatestPrimeFactor n=p) (hit : targetAt i = n) : i < n := by
  have empty := fresh_record hp ho hi hn tag hit
  rcases lt_trichotomy i n with h|h|h
  · exact h
  · subst i
    simp [recordedAt] at empty
  · have occ : before (n+1) n ≠ none := by
      rw [next_table hn]
      by_cases e : targetAt n = n
      · simp [e]
      · simp [Function.update_of_ne (Ne.symm e),recordedAt]
    exact (ever_occupied h occ (empty_before_record empty)).elim

theorem actual_entry (hp : p.Prime) (ho : p%2=1) (hn : 1 < n)
    (tag : greatestPrimeFactor n=p) (seen : before n n ≠ none) : a n = n / p := by
  suffices ∀ i ≤ n, before i n ≠ none → before i n = some (n / p) by
    simp [a,value,this n le_rfl seen]
  intro i
  induction i with
  | zero => exact fun _ h => (h rfl).elim
  | succ i ih =>
    intro le
    by_cases active : 2 ≤ i
    · rw [next_table active]
      by_cases eq : targetAt i = n
      · have h := fresh_hit hp ho active hn tag eq
        simp [eq,value,tag,record_empty_of_other (by omega : n ≠ i) h]
      rw [Function.update_of_ne (Ne.symm eq), recordedAt,
          Function.update_of_ne (by omega : n ≠ i)]
      exact ih (by omega)
    · rw [before,if_neg active]
      exact ih (by omega)

theorem reaches_fixed (hp : p.Prime) (ho : p%2=1) (hi : 2 ≤ i)
    (lt : i < n) (src : greatestPrimeFactor (a i)=p)
    (tag : greatestPrimeFactor n=p) (fixed : a n = n) :
    1 < targetAt i ∧ targetAt i < n ∧ greatestPrimeFactor (targetAt i) = p := by
  classical
  have pd : p ∣ a i := src ▸ gpf_dvd (a i)
  have nd : p ∣ n := tag ▸ gpf_dvd n
  have hle : a i ≤ i := Nat.le_of_dvd (by omega) (a_dvd i)
  have ha : 1 < a i := by have := gpf_le (a i); have := hp.one_lt; omega
  have hn : targetAt i ≠ n := by
    intro e
    have occ := ever_occupied lt (occupied_after_hit hi)
    rw [e] at occ
    exact occ (fixed_is_empty_earlier (by omega) le_rfl fixed)
  by_cases ip : i.Prime
  · have eq := (Nat.prime_dvd_prime_iff_eq hp ip).mp (pd.trans (a_dvd i))
    subst i
    rw [(prime_start hp ho).2] at hn ⊢
    have h := hp.two_le
    have g := gpf_mul (t:=2) hp (by decide) (fun r _ rd =>
      (Nat.le_of_dvd (by decide : 0<2) rd).trans h)
    rw [mul_comm p 2] at g
    refine ⟨by omega, ?_, g⟩
    by_contra! bad
    have := two_or_more_multiple hp.pos (by omega) nd (by omega)
    omega
  have pow : ¬ ∃ e : ℕ, a i = 2^e := by
    rintro ⟨e,he⟩
    rw [he] at pd
    exact odd_prime_does_not_divide_two hp ho (hp.dvd_of_dvd_pow pd)
  let S := {m : ℕ | a i < m ∧ p ∣ m ∧ greatestPrimeFactor m ≤ p ∧ recordedAt i m = none}
  have teq : targetAt i = sInf S := by
    unfold targetAt chosenIndex
    rw [if_neg ip, if_neg pow,src]
  have mem : n ∈ S := ⟨by omega,nd,tag.le,record_empty_of_other lt.ne'
    (fixed_is_empty_earlier (by omega) lt.le fixed)⟩
  have hit : targetAt i ∈ S := teq.symm ▸ Nat.sInf_mem ⟨n,mem⟩
  have low := hit.1
  exact ⟨by omega,lt_of_le_of_ne (teq ▸ Nat.sInf_le mem) hn,
    le_antisymm hit.2.2.1 (gpf_upper hp hit.2.1 (by omega))⟩

noncomputable def sends (p n : ℕ) :=
  (Finset.range n).filter fun i => 2 ≤ i ∧ greatestPrimeFactor (a i)=p
noncomputable def reads (p n : ℕ) :=
  (Finset.range n).filter fun i => 2 ≤ i ∧ greatestPrimeFactor i=p ∧ a i ≠ i

theorem unseen_iff (hn : 1 < n) : before n n = none ↔ a n = n := by
  exact ⟨fun h => by simp [a,value,h],fixed_is_empty_earlier hn le_rfl⟩

theorem read_budget (hp : p.Prime) (ho : p%2=1) {m n : ℕ} (lim : m ≤ n+1) :
    (reads p m).card ≤ (sends p n).card := by
  classical
  have h (j : ℕ) (hj : j ∈ reads p m) : ∃ i ∈ sends p n, targetAt i = j := by
    obtain ⟨r,hj,tag,ne⟩ := Finset.mem_filter.mp hj
    obtain ⟨i,hi,lt,eq⟩ := earlier_hit le_rfl (mt (unseen_iff hj).mp ne)
    have := Finset.mem_range.mp r
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      hi,(origin hp ho hj tag eq).1⟩,eq⟩
  exact (Finset.card_le_card (show reads p m ⊆ (sends p n).image targetAt from
    fun j hj => Finset.mem_image.mpr (h j hj))).trans Finset.card_image_le

theorem send_budget (hp : p.Prime) (ho : p%2=1) {n : ℕ}
    (tag : greatestPrimeFactor n=p) (fixed : a n = n) :
    (sends p n).card ≤ (reads p n).card := by
  have hits (i : ℕ) (hi : i ∈ sends p n) := by
    obtain ⟨r,lo,s⟩ := Finset.mem_filter.mp hi
    exact reaches_fixed hp ho lo (Finset.mem_range.mp r) s tag fixed
  have low (i : ℕ) (hi : i ∈ sends p n) := (Finset.mem_filter.mp hi).2.1
  have sep (i j : ℕ) (u : i ∈ sends p n) (v : j ∈ sends p n) (lt : i < j)
      (eq : targetAt i = targetAt j) : False := by
    have occ := ever_occupied lt (occupied_after_hit (low i u))
    rw [eq] at occ
    exact occ (fresh_hit hp ho (low j v) (hits j v).1 (hits j v).2.2 rfl)
  refine Finset.card_le_card_of_injOn targetAt ?_ ?_
  · intro i hi
    obtain ⟨h,lt,g⟩ := hits i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,h,g,?_⟩
    intro f
    have early := forward hp ho (low i hi) h g (rfl : targetAt i = targetAt i)
    exact ever_occupied early (occupied_after_hit (low i hi)) ((unseen_iff h).mpr f)
  · intro i hi j hj same
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (sep i j hi hj lt same).elim
    · exact eq
    · exact (sep j i hj hi gt same.symm).elim

noncomputable def balance (p n : ℕ) : ℤ :=
  ((sends p n).card : ℤ) - (reads p n).card

theorem balance_step (p i : ℕ) :
    balance p (i+1) = balance p i +
      (if 2 ≤ i ∧ greatestPrimeFactor (a i)=p then 1 else 0) -
      (if 2 ≤ i ∧ greatestPrimeFactor i=p ∧ a i ≠ i then 1 else 0) := by
  unfold balance sends reads
  rw [Finset.range_add_one,Finset.filter_insert,Finset.filter_insert]
  have h (P : ℕ → Prop) [DecidablePred P] : i ∉ (Finset.range i).filter P := by simp
  split_ifs <;> (try simp only [Finset.card_insert_of_notMem (h _)]) <;> omega

theorem fixed_zero (hp : p.Prime) (ho : p%2=1) (hn : 1 < n)
    (tag : greatestPrimeFactor n=p) : a n = n ↔ balance p n = 0 := by
  constructor
  · intro f
    have := send_budget hp ho tag f
    have := read_budget hp ho (Nat.le_succ n)
    unfold balance
    omega
  · intro z
    by_contra ne
    have more := read_budget hp ho (le_refl (n+1))
    have r : (reads p (n+1)).card = (reads p n).card + 1 := by
      unfold reads
      rw [Finset.range_add_one,Finset.filter_insert,if_pos ⟨hn,tag,ne⟩,
        Finset.card_insert_of_notMem (by simp)]
    unfold balance at z
    omega

noncomputable def event (p i : ℕ) : Event :=
  if i < 2 then skip else if greatestPrimeFactor i = p then
    if greatestPrimeFactor (i / p) = p then special else ordinary
  else if greatestPrimeFactor (a i) = p then incoming else skip

theorem actual_step (hp : p.Prime) (ho : p%2=1) (i : ℕ) :
    balance p (i+1) = step (balance p i) (event p i) := by
  have nonneg : 0 ≤ balance p i := by
    have := read_budget hp ho (Nat.le_succ i)
    unfold balance
    omega
  rw [balance_step]
  by_cases hi : i < 2
  · simp [event,hi,not_le.mpr hi,step]
  have hi' := Nat.le_of_not_lt hi
  by_cases tag : greatestPrimeFactor i=p
  · have iff := fixed_zero hp ho hi' tag
    by_cases f : a i = i
    · have z := iff.mp f
      simp [event,hi,tag,hi',f,z]
      split <;> simp [step]
    have pos : 0 < balance p i := by have := mt iff.mpr f; omega
    have ent := actual_entry hp ho hi' tag (mt (unseen_iff hi').mp f)
    by_cases g : greatestPrimeFactor (i / p) = p
    · have ge : greatestPrimeFactor (a i) = p := ent ▸ g
      simp [event,hi,tag,hi',f,ge,g,step, max_eq_right (by omega : 1 ≤ balance p i)]
    · have ge : greatestPrimeFactor (a i) ≠ p := ent ▸ g
      simp [event,hi,tag,hi',f,ge,g,step,pos.ne']
  · by_cases g : greatestPrimeFactor (a i) = p <;> simp [event,hi,hi',tag,g,step]

theorem exact_balance (hp : p.Prime) (ho : p%2=1) (n : ℕ) :
    ((List.range n).map (event p)).foldl step 0 = balance p n := by
  induction n with
  | zero => simp [balance,sends,reads]
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.foldl_append,ih,actual_step hp ho]
    rfl

theorem fixed_record (hp : p.Prime) (ho : p%2=1) (hn : 1 < n)
    (tag : greatestPrimeFactor n=p) :
    let v := ((List.range n).map (event p)).foldl scan init
    a n = n ↔ v.d = v.peak ∧ (v.peak-v.anchor)%2=0 := by
  rw [fixed_zero hp ho hn tag, ← exact_balance hp ho n]
  exact MarkRecord.empty _

#print axioms fixed_record
end OMA.R_oeis_a348846_R2
