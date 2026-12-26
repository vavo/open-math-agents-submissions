# Bounding the support of a Promislow unit using only its own weight

This is a written argument for the confinement question in [MO 513417](https://mathoverflow.net/questions/513417), not a proof of minimality. Compare [Tabei, Theorem 7.2](https://arxiv.org/abs/2609.17559), which uses the sum of the two support sizes. Here the input parameter is the size of just one support. The determinant formulation also appears in the Left to Solve reduction tree for MO 513417.

**Claim.** Suppose a unit over $\mathbb F_2$ has weight $s$ and meets at least three of the four translation cosets. Some unit of the same weight, with the same number of terms per coset, has all three coordinates in $[0,1+4^{s-3}]$ in the affine model below. Its inverse has coordinates of absolute value at most $3(1+4^{s-3})$.

## The model and criterion

Let $D_0=I$ and let $D_1,D_2,D_3$ preserve respectively the first, second and third coordinate and negate the other two. Index these matrices by two-bit labels with xor addition. The group consists of pairs $(u,i)$ with the parity of $u$ equal to $000,110,011,101$ for labels $0,1,2,3$ respectively. The product has vector $u+D_i v$ and label $i+j$. Use generators $a=((1,1,0),1)$ and $b=((0,1,1),2)$.

These satisfy the defining relations, and their squares and $(ab)^2$ translate by $(2,0,0),(0,2,0),(0,0,-2)$. To see faithfulness in the presentation, put $x=a^2,y=b^2,z=(ab)^2$. The relations imply $(ba)^2(ab)^2=1$ by simplifying $bab a^2 b ab=b a^{-1} b^2 ab=1$. Thus each of $a,b$ inverts $z$ by conjugation. The three squares commute, their subgroup is normal, and the quotient has order at most four because $a,b,ab$ all have order at most two there. The affine images distinguish the four labels and every triple of translation powers.

Write $f_i$ for the Laurent polynomial of the support of label $i$. Use the matrix $M_{ij}=D_i f_{i+j}$ where signs act on exponents. This representation is a ring homomorphism by the displayed group multiplication and is injective by its first row. If the element is a unit, its determinant is a Laurent monomial. Applying any $D_k$ simultaneously permutes rows and columns by xor with $k$, so the exponent is fixed by all sign changes. Thus the determinant is 1.

Conversely, for determinant 1 the inverse is the adjugate. It has the same equivariance under sign changes and simultaneous index shifts. Each product in inverse entry $(i,j)$ uses all rows except $j$ and all columns except $i$. Summing the term labels by xor gives $i+j$, so its first row has the correct four parities. Equivariance then puts the inverse in the image. Each exponent in the inverse is a sum of three signed support vectors, giving the asserted inverse bound once the forward bound holds.

## Pairing and the gap cone

Expand $\det M+1=0$ with multiplicities. Pair terms of the same exponent arbitrarily within each fiber, which has even size. Preserve only the equations from these pairs. Further coincidences preserve cancellation.

Fix an axis. The unknowns are the corresponding coordinates of the original $s$ terms. Split them according to the sign of their label on this axis. Each monomial in the expansion has coefficient sum zero in each sign group. Indeed the sum of the row signs vanishes, as does the sum of row signs multiplied by label signs, since the products are the column signs. The extra constant also has this property.

In each sign group, sort distinct coordinate values, keeping original ties. Use the gaps between successive distinct values as variables. There are $m\le s-2$ gaps. Each paired equation has at most four positive and four negative occurrences in the original coordinates, counted with multiplicity. Match positives and negatives in each sign group. Every difference gives a signed row of consecutive ones on the concatenated gap list. Thus every row of the matrix $A$ of the resulting homogeneous system is a sum of at most four signed intervals.

Write $r=\operatorname{rank}A$ and $d=m-r$. The nonnegative kernel cone has a strictly positive integral point $g$, the original gaps. There is at least one odd gap because at least one sign group contains both labels, which have opposite parity on this axis.

## Bounding the rays

On the support of a primitive extreme ray of size $k$, the restricted matrix has rank $k-1$. Otherwise a small perturbation in each direction inside its kernel contradicts extremality. Take $k-1$ independent restricted rows. The signed maximal minors form a nonzero integral kernel vector, proportional to the ray. Since they have the same sign, their absolute sum equals the absolute determinant after appending an all-ones row. It bounds the sum of the primitive coordinates.

Restricting to an ordered subset of columns preserves intervals. Multilinearity expands this determinant into at most $4^{k-1}$ signed interval-row determinants. Each has absolute value at most one. Indeed, taking adjacent column differences from right to left leaves at most one entry of each sign per row. Expand down a column with at most one nonzero entry if available. Otherwise all rows have one of each sign and the matrix is singular. This proves the bound by induction. Hence the sum along each primitive extreme ray is at most $4^r$.

By conic Carathéodory, $g$ is a sum of at most $d$ primitive extreme rays with positive real coefficients. From each coefficient subtract an even integer to leave it in $(0,2]$. This preserves all gap parities and integrality, and keeps every gap positive. For $d\ge2$ the new coordinate sum is at most $2d\,4^r\le4^{m-1}$. For $d=1$ the original multiplier is an integer by primitivity, necessarily odd because of the odd gap. Use the primitive ray itself.

Set each sign group's initial value to zero or one according to its original parity. The resulting coordinates are at most $1+4^{s-3}$. Repeat independently on every axis. Labels and parities are unchanged. Distinct terms of the same label remain distinct because strict inequalities and ties within each sign group survive. Each paired equality still holds, so the determinant remains 1. This proves the claim.

For $s\le19$ the intrinsic width bound is $4^{16}=4294967296$. The computational exclusion in this folder reaches five. No interpolation between these two bounds is known here.
