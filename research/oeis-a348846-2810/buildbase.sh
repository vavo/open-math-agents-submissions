set -eu
{
cat <<'LEAN'
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
LEAN
sed '1d;/For each odd prime/,$d' oeis-a348846.lean
echo 'end OMA.S_oeis_a348846'
sed -n '4,701p' R2 |sed 's/^private //'
echo 'end OMA.R_oeis_a348846_R2'
} >Support.lean
