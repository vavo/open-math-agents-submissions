import Period
open OMA.S_mo_404618 Function
namespace OMA.Chase.Wide
set_option maxRecDepth 48000
set_option maxHeartbeats 4000000

def canvas (s : ℕ) : ℕ :=
  middle % 2^18944 ||| ((middle >>> 18944) <<< (18944+s))

def headAt (s : ℕ) : ℕ := 106042+4*s

def inside (s a _B : ℕ) : Bool :=
  decide (45 ≤ a / 4 % 256 ∧ a / 4 % 256 ≤ 156+s ∧ 256 ≤ a / 4 ∧ a / 4 < 29696)

def Checked (s m : ℕ) : Prop :=
  s ≤ 90 ∧ s%2=0 ∧ (m+1)%4=2 ∧
  Big.run1 (inside s) (fun a B => Nat.beq (Big.nxt B a (a/4)) 214) m (headAt s) (canvas s) = true

instance (s m : ℕ) : Decidable (Checked s m) := by unfold Checked; infer_instance
lemma ok0 : Checked 0 2189 := by decide +kernel
lemma ok2 : Checked 2 2053 := by decide +kernel
lemma ok4 : Checked 4 2717 := by decide +kernel
lemma ok6 : Checked 6 1981 := by decide +kernel
lemma ok8 : Checked 8 2717 := by decide +kernel
lemma ok10 : Checked 10 3833 := by decide +kernel
lemma ok12 : Checked 12 2721 := by decide +kernel
lemma ok14 : Checked 14 2873 := by decide +kernel
lemma ok16 : Checked 16 2285 := by decide +kernel
lemma ok18 : Checked 18 2281 := by decide +kernel
lemma ok20 : Checked 20 2125 := by decide +kernel
lemma ok22 : Checked 22 2269 := by decide +kernel
lemma ok24 : Checked 24 2165 := by decide +kernel
lemma ok26 : Checked 26 2357 := by decide +kernel
lemma ok28 : Checked 28 2529 := by decide +kernel
lemma ok30 : Checked 30 2457 := by decide +kernel
lemma ok32 : Checked 32 2549 := by decide +kernel
lemma ok34 : Checked 34 2949 := by decide +kernel
lemma ok36 : Checked 36 7541 := by decide +kernel
lemma ok38 : Checked 38 6861 := by decide +kernel
lemma ok40 : Checked 40 12257 := by decide +kernel
lemma ok44 : Checked 44 5625 := by decide +kernel
lemma ok46 : Checked 46 6689 := by decide +kernel
lemma ok48 : Checked 48 4969 := by decide +kernel
lemma ok50 : Checked 50 12761 := by decide +kernel
lemma ok56 : Checked 56 3765 := by decide +kernel
lemma ok60 : Checked 60 3865 := by decide +kernel
lemma ok62 : Checked 62 3957 := by decide +kernel
lemma ok64 : Checked 64 4049 := by decide +kernel
lemma ok66 : Checked 66 4141 := by decide +kernel
lemma ok68 : Checked 68 4249 := by decide +kernel
lemma ok70 : Checked 70 4333 := by decide +kernel
lemma ok72 : Checked 72 4445 := by decide +kernel
lemma ok74 : Checked 74 8261 := by decide +kernel
lemma ok76 : Checked 76 5065 := by decide +kernel
lemma ok78 : Checked 78 5433 := by decide +kernel
lemma ok80 : Checked 80 5213 := by decide +kernel
lemma ok82 : Checked 82 7445 := by decide +kernel
lemma ok84 : Checked 84 8497 := by decide +kernel
lemma ok88 : Checked 88 5665 := by decide +kernel
lemma ok90 : Checked 90 5609 := by decide +kernel

#print axioms ok90
end OMA.Chase.Wide
