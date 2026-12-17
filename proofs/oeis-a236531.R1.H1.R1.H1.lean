import OMAReductions.R_oeis_a236531_R1_H1_R1

-- Credit: @vavo
open OMA.S_oeis_a236531

namespace TwinSums

private def LeftOK (k : ℕ) := 0 < k ∧ (6*k-1).Prime ∧ (6*k+1).Prime
private def RightOK (m : ℕ) := 0 < m ∧ (prime m+2).Prime ∧ (3*prime m-10).Prime
private def Rep (n : ℕ) := ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧
  (6*k-1).Prime ∧ (6*k+1).Prime ∧ (prime m+2).Prime ∧ (3*prime m-10).Prime

private theorem pair {k m : ℕ} (a : LeftOK k) (b : RightOK m) : Rep (k+m) :=
  ⟨k,m,a.1,b.1,rfl,a.2.1,a.2.2,b.2⟩

-- Compute ranks by counting primes in consecutive disjoint intervals.
private theorem advance {a b u v : ℕ} (h : Nat.count Nat.Prime a = u)
    (t : Nat.count (fun i => Nat.Prime (a+i)) b = v) :
    Nat.count Nat.Prime (a+b) = u+v := by
  rw [Nat.count_add, h, t]

private theorem rank0 : Nat.count Nat.Prime 0 = 0 := rfl

-- All rank computations end by 3251. Below this bound every composite
-- number greater than one has a proper divisor between 2 and 57.
private def trial (x : ℕ) : Bool :=
  if x ≤ 3251 then decide (2 ≤ x) && (List.range 58).all fun d =>
    decide (d < 2) || decide (x ≤ d) || decide (x % d ≠ 0)
  else decide x.Prime

private theorem trial_spec (x : ℕ) : trial x = true ↔ x.Prime := by
  unfold trial
  split
  · rename_i bound
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true]
    constructor
    · rintro ⟨hx, h⟩
      refine Nat.prime_def_le_sqrt.mpr ⟨hx, fun d hd he dv => ?_⟩
      have hs : Nat.sqrt x < 58 := Nat.sqrt_lt.mpr (by omega)
      have hl := Nat.sqrt_lt_self (show 1 < x by omega)
      rcases h d (by omega) with ((a|a)|a)
      · omega
      · omega
      · exact a (Nat.mod_eq_zero_of_dvd dv)
    · intro hp
      refine ⟨hp.two_le, fun d _ => ?_⟩
      by_cases h : x % d = 0
      · rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h1|h1
        · exact Or.inl (Or.inl (by omega))
        · exact Or.inl (Or.inr (by omega))
      · exact Or.inr h
  · simp

private theorem fastCount (a b : ℕ) :
    Nat.count (fun i => Nat.Prime (a+i)) b =
      Nat.count (fun i => trial (a+i) = true) b := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [Nat.count_succ, ih, trial_spec]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank5 : Nat.count Nat.Prime 5 = 2 :=
  advance (b := 5) (v := 2) rank0 (by rw [fastCount]; decide +kernel)
private theorem r3 : RightOK 3 := by
  have h : prime 3 = 5 := by
    have e := Nat.nth_count (p := Nat.Prime) (n := 5) (by norm_num)
    rw [rank5] at e
    exact e
  norm_num [RightOK, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank11 : Nat.count Nat.Prime 11 = 4 :=
  advance (b := 6) (v := 2) rank5 (by rw [fastCount]; decide +kernel)
private theorem r5 : RightOK 5 := by
  have h : prime 5 = 11 := by
    have e := Nat.nth_count (p := Nat.Prime) (n := 11) (by norm_num)
    rw [rank11] at e
    exact e
  norm_num [RightOK, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank17 : Nat.count Nat.Prime 17 = 6 :=
  advance (b := 6) (v := 2) rank11 (by rw [fastCount]; decide +kernel)
private theorem r7 : RightOK 7 := by
  have h : prime 7 = 17 := by
    have e := Nat.nth_count (p := Nat.Prime) (n := 17) (by norm_num)
    rw [rank17] at e
    exact e
  norm_num [RightOK, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank41 : Nat.count Nat.Prime 41 = 12 :=
  advance (b := 24) (v := 6) rank17 (by rw [fastCount]; decide +kernel)
private theorem r13 : RightOK 13 := by
  have h : prime 13 = 41 := by
    have e := Nat.nth_count (p := Nat.Prime) (n := 41) (by norm_num)
    rw [rank41] at e
    exact e
  norm_num [RightOK, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank59 : Nat.count Nat.Prime 59 = 16 :=
  advance (b := 18) (v := 4) rank41 (by rw [fastCount]; decide +kernel)
private theorem r17 : RightOK 17 := by
  have h : prime 17 = 59 := by
    have e := Nat.nth_count (p := Nat.Prime) (n := 59) (by norm_num)
    rw [rank59] at e
    exact e
  norm_num [RightOK, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank101 : Nat.count Nat.Prime 101 = 25 :=
  advance (b := 42) (v := 9) rank59 (by rw [fastCount]; decide +kernel)
private theorem r26 : RightOK 26 := by
  have h : prime 26 = 101 := by
    have e := Nat.nth_count (p := Nat.Prime) (n := 101) (by norm_num)
    rw [rank101] at e
    exact e
  norm_num [RightOK, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank107 : Nat.count Nat.Prime 107 = 27 :=
  advance (b := 6) (v := 2) rank101 (by rw [fastCount]; decide +kernel)
private theorem r28 : RightOK 28 := by
  have h : prime 28 = 107 := by
    have e := Nat.nth_count (p := Nat.Prime) (n := 107) (by norm_num)
    rw [rank107] at e
    exact e
  norm_num [RightOK, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank137 : Nat.count Nat.Prime 137 = 32 :=
  advance (b := 30) (v := 5) rank107 (by rw [fastCount]; decide +kernel)
private theorem r33 : RightOK 33 := by
  have h : prime 33 = 137 := by
    have e := Nat.nth_count (p := Nat.Prime) (n := 137) (by norm_num)
    rw [rank137] at e
    exact e
  norm_num [RightOK, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank191 : Nat.count Nat.Prime 191 = 42 :=
  advance (b := 54) (v := 10) rank137 (by rw [fastCount]; decide +kernel)
private theorem r43 : RightOK 43 := by
  have h : prime 43 = 191 := by
    have e := Nat.nth_count (p := Nat.Prime) (n := 191) (by norm_num)
    rw [rank191] at e
    exact e
  norm_num [RightOK, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank255 : Nat.count Nat.Prime 255 = 54 :=
  advance (b := 64) (v := 12) rank191 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank269 : Nat.count Nat.Prime 269 = 56 :=
  advance (b := 14) (v := 2) rank255 (by rw [fastCount]; decide +kernel)
private theorem r57 : RightOK 57 := by
  have h : prime 57 = 269 := by
    have e := Nat.nth_count (p := Nat.Prime) (n := 269) (by norm_num)
    rw [rank269] at e
    exact e
  norm_num [RightOK, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank333 : Nat.count Nat.Prime 333 = 67 :=
  advance (b := 64) (v := 11) rank269 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank347 : Nat.count Nat.Prime 347 = 68 :=
  advance (b := 14) (v := 1) rank333 (by rw [fastCount]; decide +kernel)
private theorem r69 : RightOK 69 := by
  have h : prime 69 = 347 := by
    have e := Nat.nth_count (p := Nat.Prime) (n := 347) (by norm_num)
    rw [rank347] at e
    exact e
  norm_num [RightOK, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank411 : Nat.count Nat.Prime 411 = 80 :=
  advance (b := 64) (v := 12) rank347 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank431 : Nat.count Nat.Prime 431 = 82 :=
  advance (b := 20) (v := 2) rank411 (by rw [fastCount]; decide +kernel)
private theorem r83 : RightOK 83 := by
  have h : prime 83 = 431 := by
    have e := Nat.nth_count (p := Nat.Prime) (n := 431) (by norm_num)
    rw [rank431] at e
    exact e
  norm_num [RightOK, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank461 : Nat.count Nat.Prime 461 = 88 :=
  advance (b := 30) (v := 6) rank431 (by rw [fastCount]; decide +kernel)
private theorem r89 : RightOK 89 := by
  have h : prime 89 = 461 := by
    have e := Nat.nth_count (p := Nat.Prime) (n := 461) (by norm_num)
    rw [rank461] at e
    exact e
  norm_num [RightOK, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank521 : Nat.count Nat.Prime 521 = 97 :=
  advance (b := 60) (v := 9) rank461 (by rw [fastCount]; decide +kernel)
private theorem r98 : RightOK 98 := by
  have h : prime 98 = 521 := by
    have e := Nat.nth_count (p := Nat.Prime) (n := 521) (by norm_num)
    rw [rank521] at e
    exact e
  norm_num [RightOK, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank569 : Nat.count Nat.Prime 569 = 103 :=
  advance (b := 48) (v := 6) rank521 (by rw [fastCount]; decide +kernel)
private theorem r104 : RightOK 104 := by
  have h : prime 104 = 569 := by
    have e := Nat.nth_count (p := Nat.Prime) (n := 569) (by norm_num)
    rw [rank569] at e
    exact e
  norm_num [RightOK, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank599 : Nat.count Nat.Prime 599 = 108 :=
  advance (b := 30) (v := 5) rank569 (by rw [fastCount]; decide +kernel)
private theorem r109 : RightOK 109 := by
  have h : prime 109 = 599 := by
    have e := Nat.nth_count (p := Nat.Prime) (n := 599) (by norm_num)
    rw [rank599] at e
    exact e
  norm_num [RightOK, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank641 : Nat.count Nat.Prime 641 = 115 :=
  advance (b := 42) (v := 7) rank599 (by rw [fastCount]; decide +kernel)
private theorem r116 : RightOK 116 := by
  have h : prime 116 = 641 := by
    have e := Nat.nth_count (p := Nat.Prime) (n := 641) (by norm_num)
    rw [rank641] at e
    exact e
  norm_num [RightOK, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank705 : Nat.count Nat.Prime 705 = 126 :=
  advance (b := 64) (v := 11) rank641 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank769 : Nat.count Nat.Prime 769 = 135 :=
  advance (b := 64) (v := 9) rank705 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank809 : Nat.count Nat.Prime 809 = 139 :=
  advance (b := 40) (v := 4) rank769 (by rw [fastCount]; decide +kernel)
private theorem r140 : RightOK 140 := by
  have h : prime 140 = 809 := by
    have e := Nat.nth_count (p := Nat.Prime) (n := 809) (by norm_num)
    rw [rank809] at e
    exact e
  norm_num [RightOK, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank873 : Nat.count Nat.Prime 873 = 150 :=
  advance (b := 64) (v := 11) rank809 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank881 : Nat.count Nat.Prime 881 = 151 :=
  advance (b := 8) (v := 1) rank873 (by rw [fastCount]; decide +kernel)
private theorem r152 : RightOK 152 := by
  have h : prime 152 = 881 := by
    have e := Nat.nth_count (p := Nat.Prime) (n := 881) (by norm_num)
    rw [rank881] at e
    exact e
  norm_num [RightOK, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank945 : Nat.count Nat.Prime 945 = 160 :=
  advance (b := 64) (v := 9) rank881 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank1009 : Nat.count Nat.Prime 1009 = 168 :=
  advance (b := 64) (v := 8) rank945 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank1031 : Nat.count Nat.Prime 1031 = 172 :=
  advance (b := 22) (v := 4) rank1009 (by rw [fastCount]; decide +kernel)
private theorem r173 : RightOK 173 := by
  have h : prime 173 = 1031 := by
    have e := Nat.nth_count (p := Nat.Prime) (n := 1031) (by norm_num)
    rw [rank1031] at e
    exact e
  norm_num [RightOK, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank1049 : Nat.count Nat.Prime 1049 = 175 :=
  advance (b := 18) (v := 3) rank1031 (by rw [fastCount]; decide +kernel)
private theorem r176 : RightOK 176 := by
  have h : prime 176 = 1049 := by
    have e := Nat.nth_count (p := Nat.Prime) (n := 1049) (by norm_num)
    rw [rank1049] at e
    exact e
  norm_num [RightOK, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank1113 : Nat.count Nat.Prime 1113 = 186 :=
  advance (b := 64) (v := 11) rank1049 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank1177 : Nat.count Nat.Prime 1177 = 193 :=
  advance (b := 64) (v := 7) rank1113 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank1229 : Nat.count Nat.Prime 1229 = 200 :=
  advance (b := 52) (v := 7) rank1177 (by rw [fastCount]; decide +kernel)
private theorem r201 : RightOK 201 := by
  have h : prime 201 = 1229 := by
    have e := Nat.nth_count (p := Nat.Prime) (n := 1229) (by norm_num)
    rw [rank1229] at e
    exact e
  norm_num [RightOK, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank1277 : Nat.count Nat.Prime 1277 = 205 :=
  advance (b := 48) (v := 5) rank1229 (by rw [fastCount]; decide +kernel)
private theorem r206 : RightOK 206 := by
  have h : prime 206 = 1277 := by
    have e := Nat.nth_count (p := Nat.Prime) (n := 1277) (by norm_num)
    rw [rank1277] at e
    exact e
  norm_num [RightOK, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank1319 : Nat.count Nat.Prime 1319 = 214 :=
  advance (b := 42) (v := 9) rank1277 (by rw [fastCount]; decide +kernel)
private theorem r215 : RightOK 215 := by
  have h : prime 215 = 1319 := by
    have e := Nat.nth_count (p := Nat.Prime) (n := 1319) (by norm_num)
    rw [rank1319] at e
    exact e
  norm_num [RightOK, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank1383 : Nat.count Nat.Prime 1383 = 221 :=
  advance (b := 64) (v := 7) rank1319 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank1427 : Nat.count Nat.Prime 1427 = 224 :=
  advance (b := 44) (v := 3) rank1383 (by rw [fastCount]; decide +kernel)
private theorem r225 : RightOK 225 := by
  have h : prime 225 = 1427 := by
    have e := Nat.nth_count (p := Nat.Prime) (n := 1427) (by norm_num)
    rw [rank1427] at e
    exact e
  norm_num [RightOK, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank1487 : Nat.count Nat.Prime 1487 = 235 :=
  advance (b := 60) (v := 11) rank1427 (by rw [fastCount]; decide +kernel)
private theorem r236 : RightOK 236 := by
  have h : prime 236 = 1487 := by
    have e := Nat.nth_count (p := Nat.Prime) (n := 1487) (by norm_num)
    rw [rank1487] at e
    exact e
  norm_num [RightOK, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank1551 : Nat.count Nat.Prime 1551 = 244 :=
  advance (b := 64) (v := 9) rank1487 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank1615 : Nat.count Nat.Prime 1615 = 255 :=
  advance (b := 64) (v := 11) rank1551 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank1679 : Nat.count Nat.Prime 1679 = 263 :=
  advance (b := 64) (v := 8) rank1615 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank1743 : Nat.count Nat.Prime 1743 = 271 :=
  advance (b := 64) (v := 8) rank1679 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank1807 : Nat.count Nat.Prime 1807 = 279 :=
  advance (b := 64) (v := 8) rank1743 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank1871 : Nat.count Nat.Prime 1871 = 285 :=
  advance (b := 64) (v := 6) rank1807 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank1935 : Nat.count Nat.Prime 1935 = 295 :=
  advance (b := 64) (v := 10) rank1871 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank1999 : Nat.count Nat.Prime 1999 = 302 :=
  advance (b := 64) (v := 7) rank1935 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank2063 : Nat.count Nat.Prime 2063 = 310 :=
  advance (b := 64) (v := 8) rank1999 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank2127 : Nat.count Nat.Prime 2127 = 319 :=
  advance (b := 64) (v := 9) rank2063 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank2191 : Nat.count Nat.Prime 2191 = 327 :=
  advance (b := 64) (v := 8) rank2127 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank2255 : Nat.count Nat.Prime 2255 = 335 :=
  advance (b := 64) (v := 8) rank2191 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank2319 : Nat.count Nat.Prime 2319 = 344 :=
  advance (b := 64) (v := 9) rank2255 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank2383 : Nat.count Nat.Prime 2383 = 353 :=
  advance (b := 64) (v := 9) rank2319 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank2447 : Nat.count Nat.Prime 2447 = 362 :=
  advance (b := 64) (v := 9) rank2383 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank2511 : Nat.count Nat.Prime 2511 = 368 :=
  advance (b := 64) (v := 6) rank2447 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank2575 : Nat.count Nat.Prime 2575 = 375 :=
  advance (b := 64) (v := 7) rank2511 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank2639 : Nat.count Nat.Prime 2639 = 382 :=
  advance (b := 64) (v := 7) rank2575 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank2703 : Nat.count Nat.Prime 2703 = 393 :=
  advance (b := 64) (v := 11) rank2639 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank2767 : Nat.count Nat.Prime 2767 = 402 :=
  advance (b := 64) (v := 9) rank2703 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank2831 : Nat.count Nat.Prime 2831 = 410 :=
  advance (b := 64) (v := 8) rank2767 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank2895 : Nat.count Nat.Prime 2895 = 418 :=
  advance (b := 64) (v := 8) rank2831 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank2959 : Nat.count Nat.Prime 2959 = 426 :=
  advance (b := 64) (v := 8) rank2895 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank3023 : Nat.count Nat.Prime 3023 = 433 :=
  advance (b := 64) (v := 7) rank2959 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank3087 : Nat.count Nat.Prime 3087 = 441 :=
  advance (b := 64) (v := 8) rank3023 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank3151 : Nat.count Nat.Prime 3151 = 446 :=
  advance (b := 64) (v := 5) rank3087 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank3215 : Nat.count Nat.Prime 3215 = 454 :=
  advance (b := 64) (v := 8) rank3151 (by rw [fastCount]; decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem rank3251 : Nat.count Nat.Prime 3251 = 457 :=
  advance (b := 36) (v := 3) rank3215 (by rw [fastCount]; decide +kernel)
private theorem r458 : RightOK 458 := by
  have h : prime 458 = 3251 := by
    have e := Nat.nth_count (p := Nat.Prime) (n := 3251) (by norm_num)
    rw [rank3251] at e
    exact e
  norm_num [RightOK, h]

private theorem l1 : LeftOK 1 := by norm_num [LeftOK]
private theorem l2 : LeftOK 2 := by norm_num [LeftOK]
private theorem l3 : LeftOK 3 := by norm_num [LeftOK]
private theorem l5 : LeftOK 5 := by norm_num [LeftOK]
private theorem l7 : LeftOK 7 := by norm_num [LeftOK]
private theorem l10 : LeftOK 10 := by norm_num [LeftOK]
private theorem l12 : LeftOK 12 := by norm_num [LeftOK]
private theorem l17 : LeftOK 17 := by norm_num [LeftOK]
private theorem l18 : LeftOK 18 := by norm_num [LeftOK]
private theorem l23 : LeftOK 23 := by norm_num [LeftOK]
private theorem l25 : LeftOK 25 := by norm_num [LeftOK]
private theorem l30 : LeftOK 30 := by norm_num [LeftOK]
private theorem l32 : LeftOK 32 := by norm_num [LeftOK]
private theorem l33 : LeftOK 33 := by norm_num [LeftOK]
private theorem l38 : LeftOK 38 := by norm_num [LeftOK]
private theorem l40 : LeftOK 40 := by norm_num [LeftOK]
private theorem l45 : LeftOK 45 := by norm_num [LeftOK]
private theorem l47 : LeftOK 47 := by norm_num [LeftOK]
private theorem l52 : LeftOK 52 := by norm_num [LeftOK]
private theorem l58 : LeftOK 58 := by norm_num [LeftOK]
private theorem l70 : LeftOK 70 := by norm_num [LeftOK]
private theorem l72 : LeftOK 72 := by norm_num [LeftOK]
private theorem l77 : LeftOK 77 := by norm_num [LeftOK]
private theorem l87 : LeftOK 87 := by norm_num [LeftOK]
private theorem l95 : LeftOK 95 := by norm_num [LeftOK]
private theorem l100 : LeftOK 100 := by norm_num [LeftOK]
private theorem l103 : LeftOK 103 := by norm_num [LeftOK]
private theorem l107 : LeftOK 107 := by norm_num [LeftOK]
private theorem l110 : LeftOK 110 := by norm_num [LeftOK]
private theorem l135 : LeftOK 135 := by norm_num [LeftOK]
private theorem l137 : LeftOK 137 := by norm_num [LeftOK]
private theorem l138 : LeftOK 138 := by norm_num [LeftOK]
private theorem l143 : LeftOK 143 := by norm_num [LeftOK]
private theorem l147 : LeftOK 147 := by norm_num [LeftOK]
private theorem l170 : LeftOK 170 := by norm_num [LeftOK]
private theorem l172 : LeftOK 172 := by norm_num [LeftOK]
private theorem l175 : LeftOK 175 := by norm_num [LeftOK]
private theorem l177 : LeftOK 177 := by norm_num [LeftOK]
private theorem l182 : LeftOK 182 := by norm_num [LeftOK]
private theorem l192 : LeftOK 192 := by norm_num [LeftOK]
private theorem l205 : LeftOK 205 := by norm_num [LeftOK]
private theorem l213 : LeftOK 213 := by norm_num [LeftOK]
private theorem l215 : LeftOK 215 := by norm_num [LeftOK]
private theorem l217 : LeftOK 217 := by norm_num [LeftOK]
private theorem l220 : LeftOK 220 := by norm_num [LeftOK]
private theorem l238 : LeftOK 238 := by norm_num [LeftOK]
private theorem l242 : LeftOK 242 := by norm_num [LeftOK]
private theorem l247 : LeftOK 247 := by norm_num [LeftOK]
private theorem l248 : LeftOK 248 := by norm_num [LeftOK]
private theorem l268 : LeftOK 268 := by norm_num [LeftOK]
private theorem l270 : LeftOK 270 := by norm_num [LeftOK]
private theorem l278 : LeftOK 278 := by norm_num [LeftOK]
private theorem l283 : LeftOK 283 := by norm_num [LeftOK]
private theorem l287 : LeftOK 287 := by norm_num [LeftOK]
private theorem l298 : LeftOK 298 := by norm_num [LeftOK]
private theorem l312 : LeftOK 312 := by norm_num [LeftOK]
private theorem l313 : LeftOK 313 := by norm_num [LeftOK]
private theorem l322 : LeftOK 322 := by norm_num [LeftOK]
private theorem l325 : LeftOK 325 := by norm_num [LeftOK]
private theorem l333 : LeftOK 333 := by norm_num [LeftOK]
private theorem l338 : LeftOK 338 := by norm_num [LeftOK]
private theorem l347 : LeftOK 347 := by norm_num [LeftOK]
private theorem l348 : LeftOK 348 := by norm_num [LeftOK]
private theorem l352 : LeftOK 352 := by norm_num [LeftOK]
private theorem l355 : LeftOK 355 := by norm_num [LeftOK]
private theorem l357 : LeftOK 357 := by norm_num [LeftOK]
private theorem l373 : LeftOK 373 := by norm_num [LeftOK]
private theorem l378 : LeftOK 378 := by norm_num [LeftOK]
private theorem l385 : LeftOK 385 := by norm_num [LeftOK]
private theorem l390 : LeftOK 390 := by norm_num [LeftOK]
private theorem l397 : LeftOK 397 := by norm_num [LeftOK]
private theorem l425 : LeftOK 425 := by norm_num [LeftOK]
private theorem l432 : LeftOK 432 := by norm_num [LeftOK]
private theorem l443 : LeftOK 443 := by norm_num [LeftOK]
private theorem l448 : LeftOK 448 := by norm_num [LeftOK]
private theorem l452 : LeftOK 452 := by norm_num [LeftOK]
private theorem l455 : LeftOK 455 := by norm_num [LeftOK]
private theorem l465 : LeftOK 465 := by norm_num [LeftOK]
private theorem l467 : LeftOK 467 := by norm_num [LeftOK]
private theorem l495 : LeftOK 495 := by norm_num [LeftOK]
private theorem l500 : LeftOK 500 := by norm_num [LeftOK]

private theorem cover4 (n : ℕ) (a : 4 ≤ n) (b : n ≤ 10) : Rep n := by
  interval_cases n
  · exact pair l1 r3
  · exact pair l2 r3
  · exact pair l3 r3
  · exact pair l2 r5
  · exact pair l5 r3
  · exact pair l2 r7
  · exact pair l7 r3

private theorem cover12 (n : ℕ) (a : 12 ≤ n) (b : n ≤ 35) : Rep n := by
  interval_cases n
  · exact pair l7 r5
  · exact pair l10 r3
  · exact pair l7 r7
  · exact pair l12 r3
  · exact pair l3 r13
  · exact pair l12 r5
  · exact pair l5 r13
  · exact pair l12 r7
  · exact pair l17 r3
  · exact pair l18 r3
  · exact pair l17 r5
  · exact pair l18 r5
  · exact pair l17 r7
  · exact pair l18 r7
  · exact pair l23 r3
  · exact pair l10 r17
  · exact pair l25 r3
  · exact pair l12 r17
  · exact pair l25 r5
  · exact pair l18 r13
  · exact pair l25 r7
  · exact pair l30 r3
  · exact pair l17 r17
  · exact pair l32 r3

private theorem cover36 (n : ℕ) (a : 36 ≤ n) (b : n ≤ 59) : Rep n := by
  interval_cases n
  · exact pair l33 r3
  · exact pair l32 r5
  · exact pair l33 r5
  · exact pair l32 r7
  · exact pair l33 r7
  · exact pair l38 r3
  · exact pair l25 r17
  · exact pair l40 r3
  · exact pair l18 r26
  · exact pair l40 r5
  · exact pair l33 r13
  · exact pair l40 r7
  · exact pair l45 r3
  · exact pair l32 r17
  · exact pair l47 r3
  · exact pair l38 r13
  · exact pair l47 r5
  · exact pair l40 r13
  · exact pair l47 r7
  · exact pair l52 r3
  · exact pair l30 r26
  · exact pair l52 r5
  · exact pair l45 r13
  · exact pair l52 r7

private theorem cover60 (n : ℕ) (a : 60 ≤ n) (b : n ≤ 83) : Rep n := by
  interval_cases n
  · exact pair l47 r13
  · exact pair l58 r3
  · exact pair l45 r17
  · exact pair l58 r5
  · exact pair l47 r17
  · exact pair l58 r7
  · exact pair l40 r26
  · exact pair l10 r57
  · exact pair l40 r28
  · exact pair l52 r17
  · exact pair l1 r69
  · exact pair l58 r13
  · exact pair l3 r69
  · exact pair l70 r3
  · exact pair l17 r57
  · exact pair l72 r3
  · exact pair l33 r43
  · exact pair l72 r5
  · exact pair l52 r26
  · exact pair l72 r7
  · exact pair l77 r3
  · exact pair l38 r43
  · exact pair l77 r5
  · exact pair l70 r13

private theorem cover84 (n : ℕ) (a : 84 ≤ n) (b : n ≤ 107) : Rep n := by
  interval_cases n
  · exact pair l77 r7
  · exact pair l72 r13
  · exact pair l58 r28
  · exact pair l70 r17
  · exact pair l45 r43
  · exact pair l72 r17
  · exact pair l87 r3
  · exact pair l58 r33
  · exact pair l87 r5
  · exact pair l10 r83
  · exact pair l87 r7
  · exact pair l52 r43
  · exact pair l70 r26
  · exact pair l40 r57
  · exact pair l95 r3
  · exact pair l30 r69
  · exact pair l95 r5
  · exact pair l58 r43
  · exact pair l95 r7
  · exact pair l100 r3
  · exact pair l87 r17
  · exact pair l100 r5
  · exact pair l103 r3
  · exact pair l100 r7

private theorem cover108 (n : ℕ) (a : 108 ≤ n) (b : n ≤ 124) : Rep n := by
  interval_cases n
  · exact pair l103 r5
  · exact pair l52 r57
  · exact pair l107 r3
  · exact pair l7 r104
  · exact pair l107 r5
  · exact pair l110 r3
  · exact pair l107 r7
  · exact pair l110 r5
  · exact pair l103 r13
  · exact pair l110 r7
  · exact pair l2 r116
  · exact pair l30 r89
  · exact pair l107 r13
  · exact pair l95 r26
  · exact pair l33 r89
  · exact pair l110 r13
  · exact pair l107 r17

private theorem cover126 (n : ℕ) (a : 126 ≤ n) (b : n ≤ 149) : Rep n := by
  interval_cases n
  · exact pair l100 r26
  · exact pair l110 r17
  · exact pair l100 r28
  · exact pair l103 r26
  · exact pair l87 r43
  · exact pair l103 r28
  · exact pair l23 r109
  · exact pair l107 r26
  · exact pair l77 r57
  · exact pair l107 r28
  · exact pair l110 r26
  · exact pair l33 r104
  · exact pair l135 r3
  · exact pair l70 r69
  · exact pair l137 r3
  · exact pair l138 r3
  · exact pair l137 r5
  · exact pair l138 r5
  · exact pair l137 r7
  · exact pair l138 r7
  · exact pair l143 r3
  · exact pair l58 r89
  · exact pair l143 r5
  · exact pair l45 r104

private theorem cover150 (n : ℕ) (a : 150 ≤ n) (b : n ≤ 173) : Rep n := by
  interval_cases n
  · exact pair l147 r3
  · exact pair l138 r13
  · exact pair l147 r5
  · exact pair l110 r43
  · exact pair l147 r7
  · exact pair l138 r17
  · exact pair l143 r13
  · exact pair l100 r57
  · exact pair l18 r140
  · exact pair l70 r89
  · exact pair l147 r13
  · exact pair l135 r26
  · exact pair l58 r104
  · exact pair l137 r26
  · exact pair l147 r17
  · exact pair l137 r28
  · exact pair l138 r28
  · exact pair l110 r57
  · exact pair l135 r33
  · exact pair l143 r26
  · exact pair l137 r33
  · exact pair l143 r28
  · exact pair l103 r69
  · exact pair l170 r3

private theorem cover174 (n : ℕ) (a : 174 ≤ n) (b : n ≤ 197) : Rep n := by
  interval_cases n
  · exact pair l70 r104
  · exact pair l172 r3
  · exact pair l143 r33
  · exact pair l172 r5
  · exact pair l175 r3
  · exact pair l172 r7
  · exact pair l177 r3
  · exact pair l138 r43
  · exact pair l177 r5
  · exact pair l170 r13
  · exact pair l177 r7
  · exact pair l182 r3
  · exact pair l143 r43
  · exact pair l182 r5
  · exact pair l175 r13
  · exact pair l182 r7
  · exact pair l177 r13
  · exact pair l87 r104
  · exact pair l175 r17
  · exact pair l110 r83
  · exact pair l177 r17
  · exact pair l192 r3
  · exact pair l170 r26
  · exact pair l192 r5

private theorem cover198 (n : ℕ) (a : 198 ≤ n) (b : n ≤ 221) : Rep n := by
  interval_cases n
  · exact pair l172 r26
  · exact pair l192 r7
  · exact pair l172 r28
  · exact pair l175 r26
  · exact pair l1 r201
  · exact pair l177 r26
  · exact pair l147 r57
  · exact pair l192 r13
  · exact pair l137 r69
  · exact pair l138 r69
  · exact pair l205 r3
  · exact pair l192 r17
  · exact pair l205 r5
  · exact pair l107 r104
  · exact pair l205 r7
  · exact pair l170 r43
  · exact pair l110 r104
  · exact pair l182 r33
  · exact pair l213 r3
  · exact pair l77 r140
  · exact pair l215 r3
  · exact pair l110 r109
  · exact pair l217 r3
  · exact pair l138 r83

private theorem cover222 (n : ℕ) (a : 222 ≤ n) (b : n ≤ 245) : Rep n := by
  interval_cases n
  · exact pair l217 r5
  · exact pair l220 r3
  · exact pair l217 r7
  · exact pair l220 r5
  · exact pair l213 r13
  · exact pair l220 r7
  · exact pair l215 r13
  · exact pair l172 r57
  · exact pair l217 r13
  · exact pair l205 r26
  · exact pair l215 r17
  · exact pair l220 r13
  · exact pair l217 r17
  · exact pair l192 r43
  · exact pair l147 r89
  · exact pair l220 r17
  · exact pair l205 r33
  · exact pair l213 r26
  · exact pair l100 r140
  · exact pair l238 r3
  · exact pair l138 r104
  · exact pair l238 r5
  · exact pair l175 r69
  · exact pair l242 r3

private theorem cover246 (n : ℕ) (a : 246 ≤ n) (b : n ≤ 269) : Rep n := by
  interval_cases n
  · exact pair l220 r26
  · exact pair l242 r5
  · exact pair l220 r28
  · exact pair l242 r7
  · exact pair l247 r3
  · exact pair l248 r3
  · exact pair l247 r5
  · exact pair l248 r5
  · exact pair l247 r7
  · exact pair l248 r7
  · exact pair l213 r43
  · exact pair l32 r225
  · exact pair l215 r43
  · exact pair l242 r17
  · exact pair l247 r13
  · exact pair l248 r13
  · exact pair l205 r57
  · exact pair l220 r43
  · exact pair l247 r17
  · exact pair l248 r17
  · exact pair l238 r28
  · exact pair l52 r215
  · exact pair l242 r26
  · exact pair l33 r236

private theorem cover270 (n : ℕ) (a : 270 ≤ n) (b : n ≤ 293) : Rep n := by
  interval_cases n
  · exact pair l242 r28
  · exact pair l268 r3
  · exact pair l215 r57
  · exact pair l270 r3
  · exact pair l248 r26
  · exact pair l270 r5
  · exact pair l248 r28
  · exact pair l270 r7
  · exact pair l138 r140
  · exact pair l175 r104
  · exact pair l247 r33
  · exact pair l278 r3
  · exact pair l213 r69
  · exact pair l278 r5
  · exact pair l215 r69
  · exact pair l278 r7
  · exact pair l283 r3
  · exact pair l270 r17
  · exact pair l283 r5
  · exact pair l220 r69
  · exact pair l287 r3
  · exact pair l278 r13
  · exact pair l287 r5
  · exact pair l177 r116

private theorem cover294 (n : ℕ) (a : 294 ≤ n) (b : n ≤ 317) : Rep n := by
  interval_cases n
  · exact pair l287 r7
  · exact pair l278 r17
  · exact pair l283 r13
  · exact pair l72 r225
  · exact pair l270 r28
  · exact pair l242 r57
  · exact pair l287 r13
  · exact pair l298 r3
  · exact pair l213 r89
  · exact pair l298 r5
  · exact pair l287 r17
  · exact pair l298 r7
  · exact pair l278 r28
  · exact pair l238 r69
  · exact pair l192 r116
  · exact pair l283 r26
  · exact pair l170 r140
  · exact pair l298 r13
  · exact pair l172 r140
  · exact pair l287 r26
  · exact pair l205 r109
  · exact pair l312 r3
  · exact pair l313 r3
  · exact pair l312 r5

private theorem cover318 (n : ℕ) (a : 318 ≤ n) (b : n ≤ 341) : Rep n := by
  interval_cases n
  · exact pair l313 r5
  · exact pair l312 r7
  · exact pair l313 r7
  · exact pair l278 r43
  · exact pair l213 r109
  · exact pair l147 r176
  · exact pair l298 r26
  · exact pair l322 r3
  · exact pair l313 r13
  · exact pair l322 r5
  · exact pair l325 r3
  · exact pair l322 r7
  · exact pair l325 r5
  · exact pair l298 r33
  · exact pair l325 r7
  · exact pair l217 r116
  · exact pair l182 r152
  · exact pair l322 r13
  · exact pair l333 r3
  · exact pair l268 r69
  · exact pair l333 r5
  · exact pair l322 r17
  · exact pair l333 r7
  · exact pair l338 r3

private theorem cover342 (n : ℕ) (a : 342 ≤ n) (b : n ≤ 365) : Rep n := by
  interval_cases n
  · exact pair l325 r17
  · exact pair l338 r5
  · exact pair l287 r57
  · exact pair l338 r7
  · exact pair l333 r13
  · exact pair l278 r69
  · exact pair l322 r26
  · exact pair l143 r206
  · exact pair l347 r3
  · exact pair l348 r3
  · exact pair l347 r5
  · exact pair l348 r5
  · exact pair l347 r7
  · exact pair l352 r3
  · exact pair l313 r43
  · exact pair l352 r5
  · exact pair l355 r3
  · exact pair l352 r7
  · exact pair l357 r3
  · exact pair l348 r13
  · exact pair l357 r5
  · exact pair l247 r116
  · exact pair l357 r7
  · exact pair l352 r13

private theorem cover366 (n : ℕ) (a : 366 ≤ n) (b : n ≤ 389) : Rep n := by
  interval_cases n
  · exact pair l338 r28
  · exact pair l298 r69
  · exact pair l355 r13
  · exact pair l352 r17
  · exact pair l357 r13
  · exact pair l338 r33
  · exact pair l355 r17
  · exact pair l347 r26
  · exact pair l357 r17
  · exact pair l347 r28
  · exact pair l373 r3
  · exact pair l268 r109
  · exact pair l373 r5
  · exact pair l322 r57
  · exact pair l373 r7
  · exact pair l378 r3
  · exact pair l325 r57
  · exact pair l378 r5
  · exact pair l268 r116
  · exact pair l378 r7
  · exact pair l373 r13
  · exact pair l298 r89
  · exact pair l385 r3
  · exact pair l213 r176

private theorem cover390 (n : ℕ) (a : 390 ≤ n) (b : n ≤ 413) : Rep n := by
  interval_cases n
  · exact pair l385 r5
  · exact pair l378 r13
  · exact pair l385 r7
  · exact pair l390 r3
  · exact pair l325 r69
  · exact pair l390 r5
  · exact pair l313 r83
  · exact pair l390 r7
  · exact pair l385 r13
  · exact pair l373 r26
  · exact pair l397 r3
  · exact pair l373 r28
  · exact pair l397 r5
  · exact pair l390 r13
  · exact pair l397 r7
  · exact pair l348 r57
  · exact pair l378 r28
  · exact pair l390 r17
  · exact pair l325 r83
  · exact pair l352 r57
  · exact pair l397 r13
  · exact pair l385 r26
  · exact pair l355 r57
  · exact pair l385 r28

private theorem cover414 (n : ℕ) (a : 414 ≤ n) (b : n ≤ 437) : Rep n := by
  interval_cases n
  · exact pair l397 r17
  · exact pair l242 r173
  · exact pair l390 r26
  · exact pair l348 r69
  · exact pair l390 r28
  · exact pair l213 r206
  · exact pair l322 r98
  · exact pair l378 r43
  · exact pair l333 r89
  · exact pair l397 r26
  · exact pair l355 r69
  · exact pair l397 r28
  · exact pair l357 r69
  · exact pair l338 r89
  · exact pair l425 r3
  · exact pair l325 r104
  · exact pair l425 r5
  · exact pair l348 r83
  · exact pair l425 r7
  · exact pair l390 r43
  · exact pair l325 r109
  · exact pair l432 r3
  · exact pair l347 r89
  · exact pair l432 r5

private theorem cover438 (n : ℕ) (a : 438 ≤ n) (b : n ≤ 461) : Rep n := by
  interval_cases n
  · exact pair l425 r13
  · exact pair l432 r7
  · exact pair l397 r43
  · exact pair l352 r89
  · exact pair l425 r17
  · exact pair l270 r173
  · exact pair l355 r89
  · exact pair l432 r13
  · exact pair l443 r3
  · exact pair l390 r57
  · exact pair l443 r5
  · exact pair l432 r17
  · exact pair l443 r7
  · exact pair l448 r3
  · exact pair l348 r104
  · exact pair l448 r5
  · exact pair l397 r57
  · exact pair l452 r3
  · exact pair l443 r13
  · exact pair l452 r5
  · exact pair l455 r3
  · exact pair l452 r7
  · exact pair l455 r5
  · exact pair l448 r13

private theorem cover462 (n : ℕ) (a : 462 ≤ n) (b : n ≤ 485) : Rep n := by
  interval_cases n
  · exact pair l455 r7
  · exact pair l347 r116
  · exact pair l355 r109
  · exact pair l452 r13
  · exact pair l397 r69
  · exact pair l378 r89
  · exact pair l465 r3
  · exact pair l452 r17
  · exact pair l467 r3
  · exact pair l443 r28
  · exact pair l467 r5
  · exact pair l390 r83
  · exact pair l467 r7
  · exact pair l432 r43
  · exact pair l448 r28
  · exact pair l373 r104
  · exact pair l465 r13
  · exact pair l390 r89
  · exact pair l467 r13
  · exact pair l455 r26
  · exact pair l465 r17
  · exact pair l455 r28
  · exact pair l467 r17
  · exact pair l452 r33

private theorem cover486 (n : ℕ) (a : 486 ≤ n) (b : n ≤ 503) : Rep n := by
  interval_cases n
  · exact pair l443 r43
  · exact pair l378 r109
  · exact pair l455 r33
  · exact pair l432 r57
  · exact pair l338 r152
  · exact pair l465 r26
  · exact pair l352 r140
  · exact pair l467 r26
  · exact pair l425 r69
  · exact pair l467 r28
  · exact pair l38 r458
  · exact pair l357 r140
  · exact pair l495 r3
  · exact pair l390 r109
  · exact pair l495 r5
  · exact pair l432 r69
  · exact pair l495 r7
  · exact pair l500 r3

end TwinSums

open TwinSums in
theorem OMA.solution : OMA.R_oeis_a236531_R1_H1_R1.H1 := by
  intro n hn h11 h125 hi
  by_cases b4 : n ≤ 10
  · exact cover4 n (by omega) b4
  by_cases b12 : n ≤ 35
  · exact cover12 n (by omega) b12
  by_cases b36 : n ≤ 59
  · exact cover36 n (by omega) b36
  by_cases b60 : n ≤ 83
  · exact cover60 n (by omega) b60
  by_cases b84 : n ≤ 107
  · exact cover84 n (by omega) b84
  by_cases b108 : n ≤ 124
  · exact cover108 n (by omega) b108
  by_cases b126 : n ≤ 149
  · exact cover126 n (by omega) b126
  by_cases b150 : n ≤ 173
  · exact cover150 n (by omega) b150
  by_cases b174 : n ≤ 197
  · exact cover174 n (by omega) b174
  by_cases b198 : n ≤ 221
  · exact cover198 n (by omega) b198
  by_cases b222 : n ≤ 245
  · exact cover222 n (by omega) b222
  by_cases b246 : n ≤ 269
  · exact cover246 n (by omega) b246
  by_cases b270 : n ≤ 293
  · exact cover270 n (by omega) b270
  by_cases b294 : n ≤ 317
  · exact cover294 n (by omega) b294
  by_cases b318 : n ≤ 341
  · exact cover318 n (by omega) b318
  by_cases b342 : n ≤ 365
  · exact cover342 n (by omega) b342
  by_cases b366 : n ≤ 389
  · exact cover366 n (by omega) b366
  by_cases b390 : n ≤ 413
  · exact cover390 n (by omega) b390
  by_cases b414 : n ≤ 437
  · exact cover414 n (by omega) b414
  by_cases b438 : n ≤ 461
  · exact cover438 n (by omega) b438
  by_cases b462 : n ≤ 485
  · exact cover462 n (by omega) b462
  exact cover486 n (by omega) hi
