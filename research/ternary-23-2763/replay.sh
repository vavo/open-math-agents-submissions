#!/usr/bin/env bash
# Run from the directory containing this file, in a disposable build directory.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
echo "Working directory $out"
cp *.py *.cc quotient.cpp extensions.cpp maxradius.cpp "$out/"
cp representatives "$out/expected"
cd "$out"
flags=(-O3 -std=c++17)
if [[ "${SERIAL:-0}" == 1 ]]; then
  # The workers use only OpenMP pragmas.
  touch omp.h
  flags+=(-I.)
else
  flags+=(-fopenmp)
fi
python3 lower.py
python3 orbit.py
python3 quotient.py
python3 maps.py
for p in quotient extensions maxradius; do
  "${CXX:-g++}" "${flags[@]}" "$p.cpp" -o "$p"
done
./quotient
./extensions > representatives
cmp expected representatives
./maxradius < representatives > radii
python3 pack.py 4
python3 pack.py 5
python3 pack6.py
python3 packaudit.py
for p in wide4 wide5 wide6 audit; do
  "${CXX:-g++}" "${flags[@]}" "$p.cpp" -o "$p"
  ./"$p" > "$p.out"
  if grep -E 'WITNESS|FOUND' "$p.out"; then exit 1; fi
done
python3 checklogs.py
