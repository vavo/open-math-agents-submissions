set -eu
{
  echo 'import Window'
  echo 'import Mathlib.Data.Nat.Squarefree'
  echo 'import Mathlib.Data.Nat.Prime.Infinite'
  echo 'import Mathlib.Data.Finset.Lattice.Fold'
  sed -n '3,/^lemma multiples_of_six/{ /^lemma multiples_of_six/d;p;}' R2.source | sed 's/: ∃ j, s j = m := by/: ∃ j < i+3, s j = m := by/;/suffices ∃ j < i+3, s j = m from this.imp/d'
  echo '#print axioms after_debut'
  echo 'end OMA.R_oeis_a338347_R2'
} | sed "304,353d;373d" >Prior.lean
zsh compile.zsh Prior
