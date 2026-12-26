set -eu
{
cat <<'LEAN'
import Depth
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace OMA.R_oeis_a348846_R2
open OMA.S_oeis_a348846
LEAN
sed -n '702,996p' R2 |sed 's/^private //'
echo 'end OMA.R_oeis_a348846_R2'
} >Tail.lean
