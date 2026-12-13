# The Shields extension: statements and proof map

This document accompanies the uncompiled Lean draft. It explains the common
analytic argument and the exact scope of the public statements. The source
has not been elaborated or checked by the Lean kernel.

## 1. Geometric statements

Let $V_0,V_1,V_2,V_3$ be affinely independent points in three-dimensional
Euclidean space, and let $P$ belong to their **closed** convex hull. Write

$$
D_0=\sum_i|P-V_i|,\qquad
D_1=\sum_{i<j}\operatorname{dist}(P,[V_i,V_j]),\qquad
D_2=\sum_i\operatorname{dist}(P,F_i),
$$

where $F_i$ is the actual closed triangular face opposite $V_i$.

The combined source statement `all_three_closed_inequalities` gives

$$
\boxed{D_1<D_0,\qquad 2D_2<D_1,\qquad 2\sqrt2\,D_2<D_0.}
$$

The first coefficient $1$ and the last coefficient $2\sqrt2$ are
optimal even if $P$ must be strictly interior. The coefficient $2$ in
the middle inequality is not claimed optimal. Boundary points, including
the vertices, are part of every original statement.

`FinitePairs` proves that the ordered double sum divided by two is exactly
the sum over indexed two-element subsets. Thus no complete-graph counting
convention changes the six-edge geometric statement.

## 2. The common angular theorem

For unit vectors $u_0,\ldots,u_3$ whose convex hull contains zero, put

$$
c_{ij}=\sqrt{\frac{1+u_i\cdot u_j}{2}},\qquad
E(u,x)=\sum_{i<j}x_ix_jc_{ij}.
$$

The source proves

$$
E(u,x)\le\sum_i x_i^2
$$

for nonnegative $x$, and then for arbitrary real $x$ by absolute values.
It is strict when the directions are pairwise different and $x$ is
nonnegative and nonzero.

For positive weights, maximize $E$ on the compact set of enclosing unit
configurations. At an affinely independent configuration with strictly
positive balancing coefficients, the common normalized translation

$$
u_i(t)=\frac{u_i+t v}{|u_i+t v|}
$$

remains enclosing for sufficiently small positive and negative $t$. If

$$
\sum_i a_i=1,\quad \sum_i a_i u_i=0,\quad
\sum_i\alpha_i=0,\quad\sum_i\alpha_i u_i=v,
$$

the unnormalized new balancing coefficients are

$$
(a_i-t\alpha_i)|u_i+t v|.
$$

For an orthonormal basis $e_1,e_2,e_3$, direct differentiation gives

$$
\sum_{\ell=1}^3
\left.\frac{d^2}{dt^2}c_{ij}(u_i(t),u_j(t))\right|_{t=0,v=e_\ell}
=\frac{(1-u_i\cdot u_j)^2}{4c_{ij}}>0.
$$

The denominator is positive in this interior case. Summing with positive
weights contradicts the second derivative condition for a local maximum.
The derivative calculation is implemented through ordinary derivative rules
in `AngularJet` and the explicit formulas in `AngularVariation`.

An enclosing triple therefore exists at a maximum. For that triple, the
classical half-angle identity gives its quadratic-form bound. If

$$
A=x_0^2+x_1^2+x_2^2,\qquad B=\sum_{i=0}^2x_ic_{i3},
$$

the enclosing-triple column estimate gives $B^2\le2A$. Hence

$$
E\le\frac A2+x_3 B\le A+x_3^2.
$$

Distinct directions make the column bound strict. Zero weights are treated
by continuity for the weak inequality and by a three-variable square
completion for strictness. No eigenvalue computation or external certificate
is a premise.

## 3. Vertex–edge inequality and sharpness

After translating $P$ to zero, put $r_i=|V_i|$ and $u_i=V_i/r_i$
when every radius is positive. The angle-bisector point on the closed segment
gives

$$
\operatorname{dist}(0,[V_i,V_j])
\le\frac{2r_ir_j}{r_i+r_j}c_{ij}
\le\sqrt{r_ir_j}\,c_{ij}.
$$

The normalized directions enclose zero: original barycentric weights
$\lambda_i$ become weights proportional to $\lambda_i r_i$. Apply the
angular theorem with $x_i=\sqrt{r_i}$.

If two directions coincide but the vertices differ, their radii differ and
the segment comparison is strict. If a radius is zero, its incident edge
distances vanish; the three remaining edges are handled directly by strict
endpoint/midpoint bounds. These cases are explicit source branches.

The stronger weighted statement, valid for arbitrary real $a_i$, is

$$
\sum_{i<j}a_i a_j\operatorname{dist}(P,[V_i,V_j])
\le\sum_i a_i^2|P-V_i|.
$$

This weak weighted theorem even permits coincident vertices.

For sharpness take $P=0$, $\varepsilon>0$, and

$$
V_0=(\varepsilon,0,1),\quad
V_1=(0,\varepsilon,1),\quad
V_2=(-\varepsilon,-\varepsilon,1),\quad
V_3=(0,0,-\varepsilon).
$$

The tetrahedron is nondegenerate and the origin is strictly interior. Its
three horizontal edges have distance at least one, whereas

$$
D_0\le3+\varepsilon+2\varepsilon^2.
$$

An explicit choice of small positive $\varepsilon$ defeats every proposed
coefficient below one. The Lean argument uses these inequalities directly;
it does not require an exact moving-segment distance formula or a limiting
calculation.

## 4. Edge–face inequality

For positive face height $h_i=\operatorname{dist}(0,F_i)$, take the unit
direction of the nearest point on $F_i$. At height zero take the outward
affine-coordinate normal. Both choices satisfy

$$
u_i\cdot X\ge h_i\quad(X\in F_i).
$$

The source constructs these normals from the actual closed faces. A first
exit of a ray from the tetrahedron proves that every nonzero direction has
positive scalar product with some normal. This implies enclosure of zero;
separate height cases prove pairwise distinctness. These conclusions are
proved, not included as input assumptions.

For two unit normals with half-angle cosine $c$, simultaneous inequalities
$u\cdot X\ge a$, $v\cdot X\ge b$, $a,b\ge0$, imply

$$
|X|\ge a+b-c\sqrt{ab}.
$$

Apply this to the actual edge complementary to faces $i,j$. Summation
and the strict angular theorem with $x_i=\sqrt{h_i}$ give

$$
D_1\ge3\sum_i h_i-E(u,\sqrt h)>2\sum_i h_i=2D_2.
$$

`HalfspaceBounds` also proves the stronger pointwise estimate

$$
|X|\ge a+b-2\sqrt{ab}+\frac{\sqrt{ab}}c,
$$

when $c>0$, by an explicit dual vector. This gives the stronger uniform
statement

$$
\boxed{\frac{203}{100}D_2<D_1.}
$$

Here is the extra argument implemented by the refinement modules. Normalize
$H=\sum_i h_i=1$, order the heights $m\le b\le c\le d$, and suppose for
contradiction that $Q=D_1/H\le203/100$. Put

$$
W=\sum_{i<j}\sqrt{h_i h_j},\quad
E=\sum_{i<j}\sqrt{h_i h_j}\,c_{ij},\quad
R=\sum_{i<j}\frac{\sqrt{h_i h_j}}{c_{ij}}.
$$

All relevant half-angle cosines are positive. Finite Cauchy–Schwarz gives
$W^2\le ER$, while the angular theorem gives $E\le1$. The stronger
pointwise bound therefore yields

$$
Q\ge3-2W+R\ge3-2W+W^2.
$$

It follows that $W<59/50$ and

$$
(\sqrt m+\sqrt b+\sqrt c+\sqrt d)^2=1+2W\le\frac{84}{25}.
$$

The endpoint bounds for the six complementary edges also give
$d-b\le3/100+2m$. These two restrictions force $m<1/75$ by the following
elementary square-root argument.

For $1/75\le m\le3/25$, the three larger heights lie in the interval

$$
L=\frac{47/50-5m}{3},\qquad U=\frac{53/50+3m}{3},
$$

and their mean is $(L+U)/2$. The square-root chord gives

$$
\sqrt m+\sqrt b+\sqrt c+\sqrt d
\ge \sqrt m+\frac32(\sqrt L+\sqrt U).
$$

The right side is concave in $m$, so it is bounded below by the lesser
endpoint value. At both endpoints it is strictly greater than
$73323/40000$, whose square exceeds $84/25$. At the narrow endpoint
$m=1/75$, the exact rational witnesses are

$$
\sqrt{\frac1{75}}>\frac{11547}{100000},\quad
\sqrt{\frac{131}{450}}>\frac{53954}{100000},\quad
\sqrt{\frac{11}{30}}>\frac{60553}{100000}.
$$

Each comparison follows by squaring positive numbers. If $m\ge3/25$,
all four heights lie in $[3/25,16/25]$, and a single chord gives the still
larger lower bound $3\sqrt{3/25}+4/5$. This proves $m<1/75$ without any
polytope enumeration.

The spread bound now gives $b>131/450$. Comparing the three core edge
bounds against the presumed total $203/100$ forces their half-angle
cosines above $5/6$, hence all core inner products exceed $7/18$.
The balancing coefficients for the four unit normals then force

$$
u_0\cdot u_j<-\frac7{18}\qquad(j=1,2,3).
$$

For $s=u_0\cdot u_j$, the vector $w=u_j-su_0$ has
$|w|^2=1-s^2<(648/697)^2$. Every point on the corresponding closed edge
satisfies $w\cdot X\ge h_j$, so its distance is greater than
$(697/648)h_j$. The other three edges contribute at least $1-m$.
Consequently

$$
Q>\frac{1345}{648}(1-m)>
\frac{1345}{648}\frac{74}{75}>
\frac{203}{100},
$$

the required contradiction. The formal draft constructs the minimizing
edge points, normalizes by the positive actual face sum, and sorts by a
permutation; none of these geometric premises is assumed by the final
theorem. The constant $2.03$ is not asserted optimal.

## 5. Generalizations included in Lean

For $N\ge3$ indexed points in any finite-dimensional real inner-product
space, let $P$ genuinely minimize the sum $R$ of vertex distances. For
$2\le m<N$, the sum $E_m$ over the closed convex hulls of all indexed
$m$-subsets satisfies

$$
E_m\le\frac{\binom Nm}{N}
\sqrt{\frac{N-m}{m(N-1)}}\,R.
$$

The proof derives balanced unit-ball subgradients from the actual global
minimum, including when one or more vertices equal $P$. Reciprocal-radius
convex combinations and exact conditional second-moment identities give the
bound. Regular Gram configurations attain it; an explicit standard simplex
proves coefficient optimality, and an explicit regular tetrahedron supplies
the three-dimensional equality examples.

At a centroid the source additionally proves

$$
D_1^2\le\frac{(N-1)(N-2)}8R^2
-\frac{\binom N2}{2}\sum_i\left(r_i-\frac RN\right)^2,
$$

and the facet bound $\sum_i\operatorname{dist}(P,F_i)\le R/(N-1)$.
There is also a facet certificate from upper bounds on the actual
barycentric coordinates.

The converse classification of every median equality case and both
unrestricted higher-dimensional Shields analogues now have uncompiled
source proofs. The extension also supplies vertex–edge sharpness in the
actual dimension, the boundary lower hierarchy, and the dimension
obstruction to median equality. See the
[higher-dimensional formalization](higher_dimensional_formalization.md).
The exact weighted angular maximum and boundary sharpness constructions
remain separate research arguments.
