#!/bin/bash
set -eu
run_side(){
  n=$1
  shift
  awk -v size="$n" '$1==size' grids | ./rings 120000000 1 "$@"
}
run_side 6
run_side 7
run_side 8 0 1 2 11
run_side 9
run_side 10
run_side 11 12 0 1 2 3 24 97 31 13 65 89 23 101 107 55 5 115 19 4
run_side 12 0 13 1 109 14 2 48 129 95 26 3 7 84 59 136 139 4 122 21 34 118 25 5 15 17 16 27 28 40 41
run_side 13 0 14 1 2 6 3 5 4 15 16 17 28 35 133 139 119 127 29 18 30 31 42 32 45 56 43 44 19 89 149 41 79 49
