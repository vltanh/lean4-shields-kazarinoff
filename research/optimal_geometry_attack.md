# Optimal edge–face coefficient: geometric reduction and a failed shortcut

Research note, 2026-12-12. The unrestricted lower bound `D1 ≥ (5/2) D2`
is **not proved here**. This note gives exact reductions and a concrete
obstruction that should guide that proof. No Lean compiler or build was run.

Subsequent work proves the unrestricted coefficient [`9/4`](edge_face_nine_quarters.md)
and closes [`5/2` on the normal-enclosure boundary](global_geometric_closure.md).
The [current target note](optimal_edge_face_target.md) gives the resulting scope.

## 1. The observation point cannot simply be pushed to the boundary

For a regular tetrahedron the sum of distances to its supporting face
planes is constant throughout the tetrahedron. Near the center, all face
projections remain in their faces, so the actual closed-face sum is also
constant. The sum of distances to the six closed edges is convex and is
minimized at the center by averaging the tetrahedron's symmetry group.
Thus an interior minimum for a fixed tetrahedron is real, not a removable
artifact of the closed-face convention.

At the center, if the circumradius is `r`, every edge distance is
`r/√3` and every facet distance is `r/3`. Consequently

\[
\frac{D_1}{D_2}=\frac{3\sqrt3}{2}>\frac52.
\]

The proposed global optimum must therefore involve optimization of the
shape as well as the point. A proof that minimizes only over the point and
asserts that the minimum occurs on an edge would be invalid.

## 2. An exact obstruction to the endpoint/bisector shortcut

For enclosing unit projection normals `u_i`, facet distances `h_i`, and
the distance `q_ij` to their common closed edge, write

\[
c_{ij}=\sqrt{(1+u_i\cdot u_j)/2}.
\]

The elementary pair bounds give

\[
q_{ij}\ge L_{ij}:=
\max\left\{h_i,h_j,\frac{h_i+h_j}{2c_{ij}}\right\}.
\]

It is tempting to try to prove `ΣL_ij ≥ (5/2)Σh_i`. That statement is
false, even for an actual nondegenerate tetrahedron whose facet and edge
nearest points all lie in the relative interiors of their respective faces.

Let `v_1,v_2,v_3` be planar unit vectors with pairwise inner product `−1/2`.
In the orthogonal decomposition `ℝ³=ℝ²×ℝ`, put

\[
u_i=\left(\frac{\sqrt{399}}{20}v_i,-\frac1{20}\right)
\quad(i=1,2,3),\qquad u_4=(0,0,1),
\]

and set `h_1=h_2=h_3=1`, `h_4=12/5`. The normals positively span: the
balancing coefficients are `20/63` on each of the first three normals and
`1/21` on the fourth. The tetrahedron is

\[
T=\{x:u_i\cdot x\le h_i\text{ for }i=1,2,3,4\}.
\]

The origin is strictly interior. The apex is `(0,−20)`, and its three base
vertices are

\[
\left(-\frac{224}{5\sqrt{399}}v_i,\frac{12}{5}\right),
\qquad i=1,2,3.
\]

For each facet, the perpendicular foot is `h_i u_i`. All inner products
between distinct normals are negative, so each such foot is strictly
inside the other three halfspaces. Thus these `h_i` are the actual
closed-facet distances, and `H=Σh_i=27/5`.

For a pair among the first three normals,

\[
u_i\cdot u_j=-\frac{397}{800},\qquad
c_{ij}=\frac{\sqrt{403}}{40},\qquad
L_{ij}=\frac{40}{\sqrt{403}}<2.
\]

For a pair involving the fourth normal,

\[
L_{i4}=\max\left\{\frac{12}{5},
\frac{17}{5}\sqrt{\frac{10}{19}}\right\}<\frac52.
\]

The last strict comparison is rational after squaring:
`578/95 < 25/4`, equivalently `2312<2375`. Therefore

\[
\sum_{i<j}L_{ij}<3\cdot2+3\cdot\frac52
=\frac{27}{2}=\frac52 H.
\]

This is **not** a counterexample to the desired geometric inequality.
The actual distances are

\[
q_{ij}=\frac{40}{\sqrt{403}}\quad(1\le i<j\le3),
\qquad q_{i4}=\sqrt{\frac{2800}{399}}.
\]

For the first kind, the minimizing point is
`(u_i+u_j)/(1+u_i·u_j)`. Its scalar products with the other core normal and
with `u_4` are `−794/403` and `−80/403`, respectively, so it lies on the
actual closed edge. For the second kind the minimizing point is

\[
\left(\frac{112}{5\sqrt{399}}v_i,\frac{12}{5}\right).
\]

Its scalar product with either other core normal is `−17/25`, again
strictly below the corresponding threshold. Hence all six formulae are
for actual edge distances. Their ratio is

\[
\frac{D_1}{D_2}
=\frac59\left(\frac{40}{\sqrt{403}}+
\sqrt{\frac{2800}{399}}\right)>\frac52.
\]

The missing information in the failed shortcut is the simultaneous
two-threshold geometry. A successful proof must retain more than the
separate endpoint and bisector lower bounds, or introduce an additional
global geometric relation.

## 3. A complete symmetric family obeys the conjectured lower bound

The same construction has two parameters:

\[
u_i=(\sqrt{1-s^2}\,v_i,-s),\qquad u_4=(0,0,1),
\qquad (h_1,h_2,h_3,h_4)=(1,1,1,t),
\]

where `0<s<1` and `t>0`. These define a genuine tetrahedron with the origin
strictly interior. The perpendicular feet of every facet and edge belong
to the actual closed faces, as in the calculation above. The ratio is

\[
\mathcal R(s,t)=
\frac{3}{3+t}\left[
\frac{2}{\sqrt{1+3s^2}}+
\sqrt{\frac{1+t^2+2st}{1-s^2}}\right].
\]

Here is a short hand proof that `R(s,t)>5/2` throughout this family.
Cauchy–Schwarz, applied to the two-dimensional vector
`((t+s)/√(1-s²),1)`, gives

\[
\sqrt{\frac{1+t^2+2st}{1-s^2}}
\ge \frac56t+\frac{5s+\sqrt{11+25s^2}}6.
\]

Two elementary estimates for `0≤s≤1` finish the argument:

\[
\frac{12}{\sqrt{1+3s^2}}\ge12-7s,
\qquad \sqrt{11+25s^2}>3+2s.
\]

For the second, the difference of the squared sides is
`21(s−2/7)²+2/7>0`. For the first, both compared quantities are positive
and clearing the square gives

\[
(1-7s/12)^2(1+3s^2)-1=\frac{s}{144}p(s),
\]

where

\[
\begin{aligned}
p(s)&=147s^3-504s^2+481s-168\\
&=-168(1-s)^3-23s(1-s)^2-46s^2(1-s)-44s^3\le0.
\end{aligned}
\]

Consequently

\[
\frac{12}{\sqrt{1+3s^2}}+\sqrt{11+25s^2}+5s>15,
\]

which is exactly the desired strict comparison after the Cauchy bound.
This family is a useful check on proposed inequalities, but it does not
cover arbitrary tetrahedra and does not settle the unrestricted problem.

## 4. Exact finite projection-support reduction for the remaining problem

For a strict interior observation point, translate it to zero and let
`V` be the `3×4` matrix of the four vertex vectors. Let

\[
G=V^{\mathsf T}V.
\]

The geometric domain is equivalently described by:

- `G` is a real symmetric positive semidefinite matrix of rank three;
- there is a vector `λ` with every `λ_i>0`, `Σλ_i=1`, and `Gλ=0`.

Conversely, every such pair `(G,λ)` has a realization in `ℝ³` whose vertices
are affinely independent and whose convex hull contains zero strictly
inside. Indeed a zero affine relation belongs to the one-dimensional
kernel spanned by `λ`; its coefficient sum forces that relation to vanish.

Every proper principal submatrix `G_A` is positive definite. A vanishing
quadratic form on such a submatrix would give a kernel vector supported on
a proper subset, contradicting the full support of `λ`.

For a nonempty proper vertex set `S`, choose the minimal support `A⊆S` of
the nearest point in its convex hull. Put

\[
\Delta_A=\det G_A>0,\qquad
b_A=\operatorname{adj}(G_A)\mathbf1,\qquad
B_A=\mathbf1^{\mathsf T}b_A>0.
\]

Then the support is valid exactly when

\[
(b_A)_i>0\ (i\in A),\qquad
G_{jA}b_A\ge\Delta_A\ (j\in S\setminus A).
\]

The actual closest point has coefficients `b_A/B_A`, and its distance is
the positive number `d_S` satisfying

\[
d_S^2B_A=\Delta_A.
\]

These statements follow directly from the optimality conditions for a
positive definite quadratic form on a simplex. The equality
`G_A b_A=Δ_A 1` makes the inner product with every active vertex equal to
the squared norm; the displayed inactive inequalities are precisely the
remaining nearest-point inequalities. Conversely those inequalities imply
`⟨X,Y−X⟩≥0` for every `Y` in the face, proving minimality.

Thus there is an exact finite family of polynomial implication problems
for `2Σ_edges d_S−5Σ_facets d_S≥0`. Each edge has three possible nonempty
supports and each triangular facet has seven, giving the raw support count

\[
3^6\,7^4=1,750,329.
\]

This is an exhaustive symbolic reduction, **not** a checked enumeration:
many assignments are empty, and their inequalities have not
been discharged. There are ten Gram variables, four barycentric variables,
and ten distance variables before using normalizations and symmetries.
Taking `Σ_facets d_S=1` removes scaling; `Σλ_i=1` fixes the balancing
normalization. Positivity and rank can themselves be expressed by principal
minors and `det G=0`.

Boundary observation points are recovered by continuity from strict
interior points for each fixed nondegenerate tetrahedron. A proof of the
weak `5/2` inequality on this interior domain would therefore establish the
same weak inequality on the closed domain. Strictness at the optimal
coefficient would still require excluding equality in nondegenerate
configurations; it must not be inferred merely from the reduction.

## 5. Exploratory computation and its limit

A small numerical search used an arbitrary triangular-coordinate
tetrahedron and positive barycentric observation point, with actual segment
and triangle distances computed by active subsets. Three runs approached
edge-support configurations, with ratios near `2.528` at the parameter-box
boundary. No ratio below `5/2` was found. This is discovery evidence only;
it neither certifies the search domain nor proves a universal bound.

The exact calculations in sections 1–4 do not depend on those searches.
No claim of novelty over the literature is made by this note.
