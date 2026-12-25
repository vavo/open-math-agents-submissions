# OEIS A401737 and simultaneous witnesses

For Alper Ferudun's greedy square-free array [A401735](https://oeis.org/A401735), write T(x,y) for the color at x,y. The target [A401737](https://oeis.org/A401737) asks whether every color occurs on the diagonal. This is partial progress. Compile Escape then Middle in Lean 4.33.1 with Mathlib. Good is copied verbatim from the upstream statement.

## Two high blocks

Fix a progression a+bℕ with b positive, an arbitrary threshold k and M. There exist x<y in that progression such that every cell in [x,x+M] × [y,y+M] lies strictly above the diagonal, has color ≥k, and for each c<k every witness of c at that cell has both side length >M and first coordinate of the opposite corner >M. Existence of witnesses is part of the conclusion. This strengthens high-cell results in the existing reductions and gives uniform control over where the lower colors must appear.

Apply Mathlib's monochromatic homothetic copy theorem to the finite vector of colors truncated at k on two arrays of small translates. Put X=a+bu, z=bv. Take translates of (X,X+z) and (X,z). A single five-point configuration in (u,v) contains a square after either map, with the same starting point for both, namely the image of (0,1). The other points are (1,1), (1,0), (0,2), (1,2). An actual monochromatic square is impossible, so every component at the common start must be saturated. This proves Escape.blocks.

Take L=b(M+1), x=X+L and y=X+z+2L, using blocks of radius 4L. At (x+i,y+j) for i,j≤M, a side d≤M would hit the first high block at (x+i−d,y+j). If p=x+i−d≤M the corner (x+i,y+j−d)=(x+i,z+p+L+j−i) hits the second high block instead. This proves Escape.middle.

For a column n and threshold M, this forces all the lower colors to occur in rows beyond M in suitably chosen columns of any progression. The remaining difficulty is forcing a witness T(i,n)=c with T(i,i)=c, the condition for excluding c at (n,n).

## Finite search

RunPod CPU solsqtails-1798202759, g++ -O3 -fopenmp -march=native -mprefer-vector-width=512 -std=c++17 overlap.cpp. The program computes the first 512 rows in columns 0..1048575 with the original greedy rule. The mask for j contains bit c when some tested i<j satisfies T(i,i)=T(i,j)=c. In the upper half of that interval the longest initial segment in a mask has length 10, first at j=524537. Column 1048573 has only 0..7 in its mask despite the long run of high binary digits. These are computations, not a proof about tails. The receipt contains a source digest and exit code.

## Arbitrary words in long intervals of columns

For any finite list of colors w, row cutoff m and interval length l+1, there is a finite R such that for every N there is a y in [N,N+R] with the following property. In **each** column y through y+l the list w occurs as a subsequence of the colors in rows R through m+1 (read in decreasing order, so reverse w to read in increasing order). The chosen rows can depend on the column. In particular, along any prescribed nonconstant arithmetic progression, columns exhibiting w above the diagonal occur with bounded gaps. Lean checked Escape.words and Escape.across. Compile Uniform then Words after Middle.

The uniform version of the two-block theorem bounds both horizontal and vertical displacements independently of translation N in the column axis. Use Hales-Jewett on the six-letter alphabet Fin 2 × Fin 3, bounding both coordinates by taking a maximum over all words in the finite cube. The two blocks force all colors below a threshold k to occur past any cutoff M but inside a fixed strip, in each of M+1 consecutive columns, with bounded waiting time. The induction adding a new letter c to the front first obtains the waiting and row bound A for the shorter word. Use the strip result with k=c+1 and M=m+A+l. Inside this new interval the shorter word is available again with its own rows at most A, while the new letter is witnessed past A.

This supplies many choices for earlier rows at once. It does not prescribe their diagonal entries.

## Rows that lose their diagonal color

Write D(i)=T(i,i). Call row i a failure if T(i,y)=D(i) holds for only finitely many y. Arbitrarily long arithmetic progressions of failures would prove the full conjecture. To see this, fix k. By the finite bound in Uniform, every sufficiently long progression of rows, of any stride, contains a row attaining values >k arbitrarily late. Otherwise take a column cutoff past the finitely many exceptions in those rows and force a high cell by the monochromatic square argument with the same stride on both axes. Each value >k requires every c≤k in the same row at most i positions earlier. Thus, if all rows in the progression are failures, at least one has D(i)>k. Its diagonal witness for k proves occurrence of k. See Returns.lean. This is a sufficient condition only.

Unconditionally, each fixed color has bounded run lengths on the diagonal. In fact, take R from the bounded square argument for threshold c+1. If rows a..a+R all have D=c, then a later diagonal interval y..y+a+2R cannot be all c. There would be some entry greater than c in the first set of rows and columns y+a+R..y+a+2R. Its c witness in the same row falls in the second interval, creating a monochromatic square by symmetry. See Runs.lean.

Following the periodic strip approach on the desk by @NIGHTPURI and the known period bound in [A401736](https://oeis.org/A401736), RunPod CPU solsqcycle-1798203745 tested period 245760 with 3932160 columns. For each row i take the common start past the last period mismatch of all rows through i. Matching i consecutive entries suffices from there, since the earlier rows already repeat and each update needs at most the previous i entries of the current row. The program stops before accepting a row with inadequate data. Rows 0..130 passed, with common start 1935036. There are 23 failures. The longest progression here is 123,124,125,126,127. No conclusion for row 131 or beyond. Compile cycle.cpp like overlap.cpp and run progressions.py with receipt2. Numerical certificates have not been checked by Lean.

## Phase comparison

RunPod solsqprof-1798204013 computed every row through 130 to the same right edge, checked symmetry and a full recurrence window for period P=245760 starting at B=8P. Compile profiles.cpp as above, then run profiles.py with receipts 2 and 4. This independently reproduces the earlier counts and heights. An earlier job solsqphase-1798203989 had unequal right edges and exited 4, so its output was discarded.

The recurring color T(i,B+i) can exceed D(i), e.g. i=42 gives 5 versus 4, or fall below it, e.g. i=46 gives 3 versus 6. Forcing a larger color at B+i via the rows through i would require all colors 0 through D(i) to be witnessed. This succeeds at 61 of the first 131 indices and fails even to cover 0 through D(i)−1 at 35 of them. At i=127, D=9 and the shifted color is 2. The matched prefix via rows 0..127 has length 6. Periodicity propagates that obstruction to all later shifts by multiples of P for this fixed row cutoff. Larger rows remain possible.
