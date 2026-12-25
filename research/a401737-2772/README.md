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
