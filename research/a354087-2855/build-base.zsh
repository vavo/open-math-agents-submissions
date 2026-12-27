set -eu
# Inputs are the upstream A354087 statement and Cameron-Lyons R2, saved as R2.
sed '/^\/-- Conjecture/,$d' oeis-a354087.lean > Base.lean
echo 'end OMA.S_oeis_a354087' >>Base.lean
sed -E '1d; s/^private theorem (heads|escapes|no_shared_high|maximum_early|common_large|sparse_at_rise|fixed_window|odd_divisor|uniform_limit|missing_even) /theorem \1 /; /^theorem main /,$d' R2 >>Base.lean
echo 'end OMA.R_oeis_a354087_R2' >> Base.lean
lean -o Base.olean Base.lean
