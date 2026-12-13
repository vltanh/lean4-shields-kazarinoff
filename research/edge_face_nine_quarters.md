# A universal analytic improvement from 2.03 to 9/4

Research proof draft, 2026-12-12. The optimal proposed coefficient `5/2`
remains open. This note proves the unrestricted lower bound

\[
\boxed{Q\ge {9\over4}H}
\]

for the exact enclosing-normal halfspace problem. Consequently the actual
tetrahedral closed-edge and closed-face sums satisfy `D1 >= (9/4) D2`.
The proof consists of a norm identity, fifteen elementary scalar cut
inequalities, and a finite decomposition of the four heights. There is no
enumeration certificate or numerical premise.

## 1. The halfspace formulation

Let `u_1,...,u_4` be unit Euclidean vectors enclosing zero. Choose

\[
\alpha_i\ge0,\qquad\sum_i\alpha_i=1,\qquad
\sum_i\alpha_i u_i=0.
\]

For nonnegative heights `h_i`, put `H=sum h_i`, and let `q_ij` be the
least norm of a vector satisfying both `u_i dot z >= h_i` and
`u_j dot z >= h_j`. Assume all six pair intersections are nonempty and
their distances finite; otherwise the extended-real inequality is
immediate. Set `Q=sum_(i<j) q_ij`.

Write `w_i=alpha_i u_i` and `d_ij=norm(w_i+w_j)`. Opposite pairs have
equal lengths, so abbreviate

\[
d_1=d_{12}=d_{34},\quad
d_2=d_{13}=d_{24},\quad
d_3=d_{14}=d_{23}.
\]

The enclosing relation and triangle inequality give

\[
0\le\alpha_i\le\tfrac12,\qquad
d_{ij}\le\alpha_i+\alpha_j,
\qquad d_{ij}\le1-\alpha_i-\alpha_j.
\tag{1}
\]

If some `d_ij=0`, either its two weights are positive, in which case
`u_i=-u_j`, or both weights are zero, in which case the complementary
positive-weight pair is antipodal. An antipodal pair with nonnegative
finite thresholds has both thresholds zero. The remaining at most two
positive heights give the stronger elementary bound `Q >= (5/2)H`:
their four mixed pairs contribute twice their sum, and their common pair
contributes at least their maximum. We may therefore assume throughout
the remaining proof that all three `d_r` are positive.

## 2. The norm identity that controls the three denominators

Expansion of squared norms, using `sum w_i=0`, gives

\[
d_1^2+d_2^2+d_3^2=\sum_i\alpha_i^2.
\tag{2}
\]

For each of the three partitions `ij|kl` into opposite pairs, both
`alpha_i+alpha_j-d_ij` and `alpha_k+alpha_l-d_ij` are nonnegative.
Expanding their three products and applying (2) proves the exact identity

\[
1-(d_1+d_2+d_3)
=\sum_{ij\mid kl}
 (\alpha_i+\alpha_j-d_{ij})
 (\alpha_k+\alpha_l-d_{ij})\ge0.
\tag{3}
\]

This is the Euclidean Hlawka inequality in the present closed-quadrilateral
coordinates. The displayed algebra proves the instance needed here.
In particular,

\[
d_1+d_2+d_3\le1,
\qquad {1\over d_1}+{1\over d_2}+{1\over d_3}\ge9.
\tag{4}
\]

The second inequality is Cauchy--Schwarz. More generally, nonnegative
coefficients `c_r` satisfy

\[
\sum_{r=1}^3{c_r\over d_r}
\ge{(\sum_r\sqrt{c_r})^2\over\sum_r d_r}
\ge(\sum_r\sqrt{c_r})^2.
\tag{5}
\]

## 3. Two exact pair certificates

Both vectors

\[
{\alpha_i u_i+\alpha_j u_j\over d_{ij}},\qquad
{\alpha_j u_i+\alpha_i u_j\over d_{ij}}
\]

have norm one. The second has the same norm as the first because the
normals are unit. Evaluating either vector on a feasible pair point gives

\[
q_{ij}\ge
{\max\{\alpha_i h_i+\alpha_j h_j,
           \alpha_j h_i+\alpha_i h_j\}\over d_{ij}}.
\tag{6}
\]

Let `B(h)` be the sum of these six lower bounds. The numerator of one
pair can equivalently be written

\[
\min(\alpha_i,\alpha_j)(h_i+h_j)
 +|\alpha_i-\alpha_j|\max(h_i,h_j).
\tag{7}
\]

For a nonempty subset `S` of the four indices, define

\[
F(S)=B(\mathbf1_S)
=\sum_{\{i,j\}\subset S}{\alpha_i+\alpha_j\over d_{ij}}
 +\sum_{i\in S,\ j\notin S}
       {\max(\alpha_i,\alpha_j)\over d_{ij}}.
\tag{8}
\]

We prove all fifteen inequalities `F(S) >= (9/4)|S|` below. Symmetry
reduces them to four cardinalities; all remaining scalar cases are
printed explicitly.

## 4. The full-set cut

Opposite pairs have the same denominator, and their numerators sum to
one. Thus

\[
F(\{1,2,3,4\})={1\over d_1}+{1\over d_2}+{1\over d_3}
\ge9.
\tag{9}
\]

## 5. Two-element cuts

For `S={1,2}`, put `A=alpha_1+alpha_2` and `x=d_12`. Its three
denominator coefficients are `A` and

\[
\max(\alpha_1,\alpha_3)+\max(\alpha_2,\alpha_4),\qquad
\max(\alpha_1,\alpha_4)+\max(\alpha_2,\alpha_3).
\]

Each of the last two is at least `max(A,1-A)`. If `A>=1/2`, all three
coefficients are at least `1/2`, and (4) gives `F(S)>=9/2`.

Suppose `A<=1/2`. Then `0<x<=A`, and Cauchy on the last two denominators
gives

\[
F(S)\ge {A\over x}+{4(1-A)\over1-x}.
\tag{10}
\]

If `A<=1/5`, this expression decreases on `0<x<=A`, since

\[
{A\over x^2}\ge{1\over A}\ge{4\over1-A}
\ge{4(1-A)\over(1-x)^2}.
\]

Its value at `x=A` is five. If `1/5<=A<=1/2`, use (5) instead:

\[
F(S)\ge\bigl(\sqrt A+2\sqrt{1-A}\bigr)^2\ge\frac92.
\tag{11}
\]

For the last comparison the sum of square roots is concave in `A`;
at the interval endpoints it equals `sqrt(5)` and `3/sqrt(2)`.

## 6. Three-element cuts

Let the omitted weight be `a`. Write the other three weights as `b_j`
and put `m_j=min(a,b_j)`. Each opposite-pair denominator receives
coefficient `1-m_j`, so

\[
F(S)=\sum_{j=1}^3{1-m_j\over d_j},\qquad
0\le m_j\le a,\qquad\sum_j m_j\le1-a.
\tag{12}
\]

If `a<=1/4`, every coefficient is at least `3/4`, proving `F(S)>=27/4`
by (4). Assume `1/4<=a<=1/2`. Put `t=sqrt(1-a)` and
`T=sqrt(3/4)`, so `0<=t<=T` and `T>=3/4`. For
`c_j=1-m_j` we have `t^2<=c_j<=1` and `sum c_j>=3-t^2`.
The elementary square-root chord inequality gives

\[
c_j+t\le(1+t)\sqrt{c_j}.
\]

Indeed its difference factors as
`(sqrt(c_j)-t)(1-sqrt(c_j))>=0`. Summing and using the exact identity

\[
3-t^2+3t-3T(1+t)=(T-t)(t+4T-3)\ge0
\tag{13}
\]

proves `sum sqrt(c_j)>=3T=3sqrt(3)/2`. Thus (5) yields

\[
F(S)\ge\left({3\sqrt3\over2}\right)^2={27\over4}.
\tag{14}
\]

## 7. Singleton cuts

Let `S={i}`, write `a=alpha_i`, and let `b_1,b_2,b_3` be the other
weights. Put `c_j=max(a,b_j)`, so

\[
F(S)=\sum_j{c_j\over d_j},\qquad
c_j\ge a,\quad c_j\le\tfrac12,\quad\sum_jc_j\ge1-a.
\tag{15}
\]

### 7.1. The range `a>=1/4`

Here `F(S)>=a sum(1/d_j)>=9/4` immediately.

### 7.2. The range `1/16<=a<=1/4`

By (5), it suffices to show `sum sqrt(c_j)>=3/2`. Set `t=sqrt(a)` and
`q=sqrt(1/2)`, so `1/4<=t<=1/2` and `q<=3/4`. Since
`t^2<=c_j<=q^2`, the same square-root chord inequality gives

\[
c_j+tq\le(t+q)\sqrt{c_j}.
\]

Summing, using `sum c_j>=1-t^2`, and factoring proves the desired bound:

\[
1-t^2+3tq-\frac32(t+q)
=\left(\frac12-t\right)(t+2-3q)\ge0.
\tag{16}
\]

Both factors are nonnegative because `t<=1/2`, `t>=1/4`, and `q<=3/4`.

### 7.3. The range `a<1/16`

Let `b=min b_j` and `t=a+b`. If `t>=1/8`, every other weight exceeds
`1/16`. On `[1/16,1/2]` one has

\[
\sqrt y\ge y+\frac3{16},
\tag{17}
\]

because both sides are nonnegative and their squared comparison is
`(y-1/16)(y-9/16)<=0`. Consequently

\[
\sum_j\sqrt{c_j}\ge\sum_j\sqrt{b_j}
\ge1-a+\frac9{16}>\frac32,
\]

which finishes this subcase by (5).

Suppose instead `t<1/8`. Let `x` be the denominator for the pair with
weights `a,b`, and set `c=max(a,b)`. Then
`0<x<=t`, `c>=t/2`. The other two original weights, say `r,s`, have sum
`1-t` and are at most `1/2`. Since `sqrt(y)>=sqrt(2)y` on `[0,1/2]`,
their two numerator square roots have sum at least `sqrt(2)(1-t)`.
Cauchy therefore gives

\[
F(S)\ge {c\over x}+{2(1-t)^2\over1-x}.
\tag{18}
\]

This expression decreases on `0<x<=t`: its negative derivative term
has magnitude at least `c/t^2>=1/(2t)>4`, while its positive derivative
term is at most two. At `x=t`, (18) is at least

\[
{c\over t}+2(1-t)\ge\frac12+2(1-t)>\frac94.
\tag{19}
\]

This proves every singleton cut.

## 8. From the fifteen cuts to arbitrary heights

Order the heights as `h_pi(1)<=...<=h_pi(4)`, put `h_pi(0)=0`, and set

\[
\delta_k=h_{\pi(k)}-h_{\pi(k-1)}\ge0,
\qquad S_k=\{\pi(k),\ldots,\pi(4)\}.
\]

Then `h=sum_k delta_k 1_(S_k)` and `H=sum_k delta_k |S_k|`.
The sets are nested, so `max(h_i,h_j)` has the same decomposition by
the indicators that `S_k` meets `{i,j}`. Equation (7) consequently gives
the **exact** finite identity

\[
B(h)=\sum_k\delta_k F(S_k).
\tag{20}
\]

All fifteen cut inequalities established above imply

\[
Q\ge B(h)\ge\frac94\sum_k\delta_k|S_k|
=\frac94 H.
\tag{21}
\]

No flow theorem or existence of an unspecified dual optimizer is needed.

## 9. Strictness for a full-rank positive basis

If the four normals span three dimensions and their enclosing weights
are all positive, no pair of weighted normals is positively parallel.
Every triangle deficit in (3) is then strictly positive, so
`d_1+d_2+d_3<1`. Every use of (5) with positive coefficients is strict.
The exceptional small cases already give the stronger comparisons
`F(S)>=5>9/2` for two-element cuts and `F(S)>9/4` in (19).
Thus every nonempty cut is strict, and (20) gives

\[
Q>\frac94 H\qquad(H>0)
\tag{22}
\]

on this full-rank positive-enclosure stratum. The unconditional theorem
(21) is the statement needed for the global weak geometric bound.

## 10. Transfer and remaining optimum

For an actual nondegenerate tetrahedron and a point in its closed hull,
the already established nearest-closed-face normal construction supplies
enclosing unit normals, actual face distances `h_i`, and
`distance(P, complementary closed edge)>=q_ij`. Therefore (21) yields

\[
\boxed{D_1\ge\frac94D_2.}
\]

Together with the explicit interior upper obstruction from PR #3, the
optimal unrestricted coefficient now has the analytic draft bracket

\[
\boxed{\frac94\le\kappa\le\frac52.}
\]

This is a genuine universal improvement, not a numerical certificate or
a restriction to symmetric tetrahedra. It does not settle the remaining
quarter-unit gap. The `5/2` target, its equality classification, and the
full-rank critical-value problem remain separate obligations. No claim
of historical priority or Lean kernel verification is made here.
