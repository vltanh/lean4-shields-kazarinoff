# Removing the facet-boundary certificate from the closed-face transfer

Research proof draft, 2026-12-12. All arguments below are analytic. They use no
finite partition, numerical inequality, interval arithmetic, or external
certificate.

## 1. Statement

Let `T=conv(V_1,V_2,V_3,V_4)` be a nondegenerate tetrahedron and let `P` lie in the
relative interior of its face `conv(V_1,V_2,V_3)`. Translate `P` to zero. Write

\[
R=\sum_{j=1}^4 r_j,\quad r_j=\|V_j\|,\qquad
H=\sum_{i=1}^3 h_i,\quad
h_i=\operatorname{dist}(0,F_i)>0,
\]

where `F_i` is the closed face opposite `V_i`. The fourth face distance is zero.

**Facet stationary theorem.** If `H/R` is stationary under arbitrary small
changes of `V_4` and arbitrary small changes of `V_1,V_2,V_3` within their fixed
plane, then the closest point to zero on each of `F_1,F_2,F_3` belongs to the
relative interior of that triangular face.

Here the allowed changes keep zero in the relative interior of the base and
keep the tetrahedron nondegenerate; both are open conditions in these
coordinates. In particular, the theorem applies to a local maximum of `H/R`
on the stratum where the observation point is in a facet interior.

The fixed-plane version is sufficient: no stationarity condition for tilting
the base is needed.

## 2. Projection coordinates and first variation

Let `E` be the two-dimensional linear plane of the base, let `Pi_E` be
orthogonal projection onto `E`, and choose its unit normal `e` with
`e dot V_4>0`. There is a unique positive barycentric relation

\[
\lambda_1V_1+\lambda_2V_2+\lambda_3V_3=0,
\qquad \lambda_j>0,\quad \sum_{j=1}^3\lambda_j=1.
\tag{2.1}
\]

For each side face write its nearest point as

\[
X_i=h_i n_i=\sum_{j=1}^4 Q_{ij}V_j,
\quad \|n_i\|=1,\quad Q_{ij}\geq0,\quad
Q_{ii}=0,\quad \sum_jQ_{ij}=1 \qquad(1\leq i\leq3).
\tag{2.2}
\]

The closest point and its barycentric coordinates are unique. Projection
optimality gives

\[
n_i\cdot V_j\geq h_i\quad(j\ne i),
\qquad n_i\cdot V_j=h_i\quad\hbox{if }Q_{ij}>0.
\tag{2.3}
\]

Because `h_i>0`, minimization over the compact coefficient simplex and the
uniqueness of its minimizer give the derivative

\[
\nabla_{V_j}h_i=Q_{ij}n_i.
\tag{2.4}
\]

This remains valid when a minimizing coefficient is zero. One can justify it
directly by comparing the minimizing coefficient vector before and after a
perturbation and using convergence to the unique original minimizer.

Put `c=H/R`. Stationarity therefore gives

\[
c\frac{V_j}{r_j}
 =\Pi_E\sum_{i=1}^3Q_{ij}n_i\qquad(1\leq j\leq3),
\tag{2.5}
\]

and the unrestricted apex equation

\[
c\frac{V_4}{r_4}=\sum_{i=1}^3Q_{i4}n_i.
\tag{2.6}
\]

Taking scalar products with the corresponding vertex and using (2.3) gives

\[
c r_j=\sum_{i=1}^3Q_{ij}h_i\qquad(1\leq j\leq4).
\tag{2.7}
\]

We have `0<c<1`. Indeed, comparison with the centroid of each side face gives

\[
H\leq \frac23(r_1+r_2+r_3)+r_4<R.
\tag{2.8}
\]

The final strict inequality uses `r_1+r_2+r_3>0`; strictness in the centroid
comparison itself is unnecessary.

### Consequences for the supports

1. **Every row of `Q` has at least two positive entries.** A singleton row
   would have `Q_ij=1` and `h_i=r_j`; (2.7) would imply `c r_j>=r_j`, contrary
   to `c<1`.

2. **Every base column has at least one positive entry.** Otherwise (2.5)
   would give `V_j=0`, impossible for a vertex of a triangle whose relative
   interior contains zero.

3. **The apex column has at least two positive entries.** It cannot be zero
   by (2.6). If its only positive entry were `Q_i4`, equation (2.6) would make
   `n_i=V_4/r_4`. Projection equality would then give `h_i=r_4` and
   `X_i=V_4`. Uniqueness of barycentric coordinates in the face makes this a
   forbidden singleton row.

Consequently each row is either full on its three permitted columns, or has
exactly one additional zero. There is at most one zero in the apex column.

## 3. A Gram obstruction valid on the boundary

**Lemma.** Let `ABCD` be a nondegenerate tetrahedron. Suppose `P` has a convex
representation in these four vertices in which the sum of the coefficients
of `A` and `B` is positive. Suppose also that:

- the projection of `P` onto line `AB` is `B`;
- the closest point to `P` on triangle `BCD` is in the relative interior of
  segment `CD`;
- the perpendicular feet on `ABC` and `ABD` lie in the relative interiors of
  those triangular faces.

These conditions are incompatible. The lemma allows zero coefficients in the
convex representation of `P`; in particular it applies when `P` lies in the
relative interior of `ABC` or `ACD`.

**Proof.** Translate `B` to zero and write

\[
A=a,\quad P=p,\quad p\cdot a=0,\qquad
C=b-sa,\quad D=d-ta,\qquad b,d\perp a.
\]

Nondegeneracy makes `b,d` linearly independent. The foot onto plane `ABC` is
`theta b`, where `theta=(p dot b)/||b||^2`; its coefficients at `A,B,C` are

\[
s\theta,\quad 1-(1+s)\theta,\quad\theta.
\]

Its relative-interior assumption implies `s>0` and `p dot b<||b||^2`.
Likewise `t>0` and `p dot d<||d||^2`.

Let `G` be the positive-definite Gram matrix of `b,d` and let `v=(s,t)^T>0`.
Project the convex representation of `P` onto `a`-perpendicular to obtain

\[
p=z_1b+z_2d,\qquad z_1,z_2\geq0,\qquad z_1+z_2<1.
\tag{3.1}
\]

The preceding inequalities say `(Gz)_1<G_11` and `(Gz)_2<G_22`.

Write the edge foot as `X=y_1 C+y_2 D`, where `y_1,y_2>0` and
`y_1+y_2=1`. Projection stationarity along `CD` gives
`(p-X) dot C=(p-X) dot D=tau`, with

\[
\tau=(p-X)\cdot X=p\cdot X-\|X\|^2\geq0.
\]

The last sign follows by comparison with the vertex `B=0` in the projection
inequality for triangle `BCD`. Decomposing into the `a` and
`a`-perpendicular components gives

\[
Gz=(G+\|a\|^2vv^T)y+\tau\mathbf1.
\tag{3.2}
\]

If `G_12>=G_11`, the first component of (3.2) is strictly greater than or
equal to `G_11`, a contradiction: the term
`||a||^2 s(v dot y)` is strictly positive. Similarly `G_12<G_22`. Thus

\[
G^{-1}\mathbf1
=\frac1{\det G}(G_{22}-G_{12},G_{11}-G_{12})^T>0.
\]

Multiplying (3.2) by `1^T G^{-1}` gives

\[
z_1+z_2
=1+\|a\|^2(v\cdot y)\mathbf1^TG^{-1}v
  +\tau\mathbf1^TG^{-1}\mathbf1>1,
\]

contradicting (3.1). This proof uses only `z_1,z_2>=0`, not their strict
positivity. QED.

## 4. Zeros among base indices

Draw an arrow `i -> j` for an additional zero `Q_ij=0` with
`i,j in {1,2,3}` and `i!=j`. Each index has at most one outgoing arrow by
the row support bound, and at most one incoming arrow by the base column
support bound.

For such an arrow, take the scalar product of (2.5) for column `j` with
`V_i-V_j`, which lies in `E`. Every contributing row differs from `i,j`.
For that row, projection optimality gives
`n_k dot V_i>=h_k=n_k dot V_j`. Therefore

\[
V_j\cdot(V_i-V_j)\geq0,
\qquad
r_i^2\geq r_j^2+\|V_i-V_j\|^2>r_j^2.
\tag{4.1}
\]

There are no directed cycles. On three indices the nonempty zero graph is
therefore a single arrow or a directed path of length two.

We will use the following immediate consequence of the Gram lemma:

**Full complementary row rule.** If `Q_ij=0` for distinct base indices
`i,j`, and the row `k` at the remaining base index is full, the stationary
configuration is impossible.

Indeed column `j` has only row `k`. Both `V_i,V_j` belong to the full face
`F_k`, so its normal is perpendicular to `V_i-V_j`. Equation (2.5) gives
`V_j dot(V_i-V_j)=0`. Thus zero projects onto line `V_i V_j` at `V_j`.
Row `i` has its foot in the relative interior of `V_k V_4`; the base face
`V_i V_j V_k` has foot zero in its relative interior; and `F_k` has its foot
in its relative interior. Apply the lemma with

\[
(A,B,C,D)=(V_i,V_j,V_k,V_4),\qquad P=0.
\]

The convex representation of `P` uses the three base vertices positively,
so the required sum of the coefficients of `A,B` is positive.

## 5. The apex equation excludes disjoint support gaps

Define

\[
A_{j4}=\sum_{i=1}^3\frac{Q_{ij}Q_{i4}}{h_i}
\quad(1\leq j\leq4).
\]

Substitute (2.2) into the apex equation (2.6):

\[
\sum_{j=1}^3 A_{j4}V_j+
  (A_{44}-c/r_4)V_4=0.
\tag{5.1}
\]

The normal component gives `A_44=c/r_4`. The base vertices have rank two
and their positive relation (2.1) spans their kernel, so

\[
A_{j4}=a\lambda_j\qquad(j=1,2,3)
\tag{5.2}
\]

for some scalar `a`. At least one `A_j4` is positive: take a row with a
positive apex entry; it has another positive entry at a base vertex by the
row support bound. Thus `a>0`, and

\[
A_{14},A_{24},A_{34}>0.
\tag{5.3}
\]

In particular, if `Q_14=0`, then `Q_24,Q_34>0` and

\[
A_{24}=Q_{32}Q_{34}/h_3>0,
\qquad
A_{34}=Q_{23}Q_{24}/h_2>0.
\tag{5.4}
\]

Hence `Q_32,Q_23>0`. Rows 2 and 3 can then only fail to be full by having
`Q_21=0` or `Q_31=0`, respectively.

## 6. Exhaustion of the supports

There are just two cases.

### Case A: all three apex entries are positive

Every additional zero is an arrow between base indices. If one exists,
the zero graph is a single arrow or a directed path of length two. Select
the first arrow of that path (or the sole arrow). Its complementary row
has no additional zero and is full. The full complementary row rule gives
a contradiction. Thus every row is full.

### Case B: one apex entry vanishes

Relabel so that `Q_14=0`. Row 1 is supported positively on base vertices
2 and 3. Section 5 shows that the only possible other zeros are `Q_21`
and `Q_31`. They cannot both vanish because base column 1 is nonzero.
If one vanishes, its complementary row is full and the rule from Section 4
gives a contradiction.

It remains that rows 2 and 3 are both full. Their normals are perpendicular
to `V_1-V_4`. Since the apex equation uses only these two normals,

\[
V_4\cdot(V_1-V_4)=0.
\]

Apply the Gram lemma with

\[
(A,B,C,D)=(V_1,V_4,V_2,V_3),\qquad P=0.
\]

The foot on `BCD=F_1` is in the relative interior of `CD`, and the feet on
`ABC=F_3` and `ABD=F_2` are in their relative interiors. Zero has positive
coefficients at `A,C,D` and coefficient zero at `B`; the coefficient of
`A` is positive, as required. This is again impossible.

Case B never occurs. The facet stationary theorem follows.

## 7. Consequence: an analytic transfer without the facet certificate

Let

\[
H_{\rm cl}(T,P)=\sum_i\operatorname{dist}(P,F_i),
\qquad
H_{\rm pl}(T,P)=\sum_i\operatorname{dist}(P,\operatorname{aff}F_i).
\]

Use the following two previously proved analytic facts:

- For four coplanar points enclosing `P`, including degenerate or repeated
  points, `R>=2 sqrt(2) H_cl`. For a nondegenerate tetrahedron and `P` on
  an edge or at a vertex the inequality is strict, with the quantitative
  edge remainder from `closed_face_transfer.md`.
- At a full interior stationary configuration for `H_cl/R`, every face
  foot is in the relative interior of its face. This is the interior
  stationary theorem proved in Sections 2–3 of that file.

**Transfer theorem.** For every `0<kappa<=2 sqrt(2)`, the following two
universal statements are equivalent:

1. `R>=kappa H_pl` for every nondegenerate tetrahedron and every point in it.
2. `R>=kappa H_cl` for every nondegenerate tetrahedron and every point in it.

The reverse implication follows from `H_pl<=H_cl`. For the forward
implication, translate the observation point to zero and normalize `R=1`.
The set of ordered four-tuples enclosing zero is compact, and the closed
face distance sum is continuous on it, including all degeneracies. A
counterexample to statement 2 therefore gives a global maximum

\[
\max H_{\rm cl}>1/\kappa\geq1/(2\sqrt2).
\]

The coplanar theorem excludes degenerate maximizing tetrahedra, and the
strict edge theorem excludes observation points on edges or at vertices.
If the maximizing point is in a facet interior, the facet stationary
theorem just proved puts all side feet in their relative interiors; the
remaining face distance is zero. Thus `H_cl=H_pl`.
If the maximizing point is in the tetrahedron interior, the earlier
interior stationary theorem gives the same equality. Both possibilities
contradict statement 1.

If the supporting-plane statement is initially known only for observation
points strictly inside the tetrahedron, its nonstrict version on the
boundary follows by continuity, and the same proof applies.

**Strict interior corollary.** If `R>2 sqrt(2) H_pl` holds for every
nondegenerate tetrahedron and strictly interior observation point, then
`R>2 sqrt(2) H_cl` holds for every such tetrahedron and point. First obtain
the nonstrict closed-face theorem as above. An interior equality would
then be a global maximizer; the interior stationary theorem gives
`H_cl=H_pl`, contradicting the strict plane bound.

**Strictness on the boundary.** If the supporting-plane inequality is
strict also at boundary observation points, the same stationary argument
and the strict edge theorem give strictness for closed faces there as
well. Strictness on the boundary is not asserted here from an
interior-only strict supporting-plane hypothesis.

## 8. Application to the analytic supporting-plane theorem

The transfer theorem itself uses no deficit lemma or computation. The
supporting-plane theorem is now established analytically in
[supporting_plane_hand_proof.md](supporting_plane_hand_proof.md). Consequently the transfer applies at the sharp constant. The conclusion of [unrestricted_hand_proof.md](unrestricted_hand_proof.md)
explains explicitly why strictness also holds on the closed boundary.

## Appendix. A support restriction in arbitrary dimension

The mixed-entry positivity argument in Section 5 works for every simplex
of dimension `n>=2`. Let `V_1,...,V_n` span a facet plane `E` through zero and strictly enclose
zero within `E`; let `V_{n+1}` lie outside `E`. Write the positive base
relation as `sum_{j=1}^n lambda_j V_j=0`, with `sum lambda_j=1`.
For its `n` side facets use the same notation

\[
X_i=h_i n_i=\sum_{j=1}^{n+1}Q_{ij}V_j,
\quad Q_{ii}=0,\quad Q_{ij}\geq0,\quad\sum_jQ_{ij}=1.
\]

Suppose `H/R`, where `H=sum_{i=1}^n h_i` and `R=sum r_j`, is
stationary for changes of the apex and for changes of the base vertices
within `E`. Then, exactly as before,

\[
c\frac{V_{n+1}}{r_{n+1}}=\sum_iQ_{i,n+1}n_i,
\qquad c r_j=\sum_iQ_{ij}h_i.
\]

The centroid comparison gives

\[
H\leq\frac{n-1}{n}\sum_{j=1}^n r_j+r_{n+1}<R,
\]

so singleton rows are impossible. In particular an apex-positive row has
another positive entry at a base vertex. Define

\[
A_{j,n+1}=\sum_{i=1}^n\frac{Q_{ij}Q_{i,n+1}}{h_i}.
\]

Substitution into the apex equation and projection normal to `E` give

\[
A_{n+1,n+1}=c/r_{n+1},\qquad
\sum_{j=1}^n A_{j,n+1}V_j=0.
\]

Since the base relation has a one-dimensional kernel and at least one
mixed entry is positive,

\[
A_{j,n+1}=a\lambda_j>0\qquad(1\leq j\leq n)
\]

for some `a>0`. Consequently **each base vertex and the apex occur
together with positive coefficients in the nearest-point representation
on at least one side facet**. This support restriction is independent of
the tetrahedron-specific Gram obstruction and needs no computational
verification. It does not by itself say that every side-face foot is
interior when `n>3`.
