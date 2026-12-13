# Higher-dimensional Shields and converse median equality

Source draft, 2026-12-12. No Lean compiler, elaborator, build, tests, or CI
were run. This document records the mathematical argument and its source
declarations; it does not claim kernel acceptance or historical priority.

## 1. Statements and indexing

`FiniteGeometry.faceDistanceSum V P m` sums distances to the closed convex
hulls of all indexed subsets of size `m`. Thus `m=2` means edges and, for
an `n`-simplex with `n+1` vertices, `m=n` means facets. Repeated geometric
hulls remain separate when their index sets differ.

For `n ≥ 3`, an affinely independent configuration in `ℝ^n`, and every point
of its closed convex hull, the combined theorem
`shields_simplex_both` states

$$
D_1<\frac{n-1}{2}D_0,\qquad
D_{n-2}>\frac{n+1}{2}D_{n-1}.
$$

The first constant is optimal, even for strictly interior observation
points. No optimality assertion is made for the second constant.

The stronger finite-configuration vertex–edge theorem assumes only `N ≥ 4`,
distinct points, and enclosure of `P`. The ambient finite dimension may be
arbitrary. Its weighted weak form, valid even with repeated vertices, is

$$
\sum_{i<j}a_i a_j\operatorname{dist}(P,[V_i,V_j])
\leq\frac{N-2}{2}\sum_i a_i^2|V_i-P|,
\qquad a_i\in\mathbb R.
$$

Public sources: [ShieldsGeneral](../ShieldsKazarinoff/ShieldsGeneral.lean),
[ShieldsVertexGeneral](../ShieldsKazarinoff/ShieldsVertexGeneral.lean), and
[ShieldsFacetGeneral](../ShieldsKazarinoff/ShieldsFacetGeneral.lean).

## 2. Angular induction without a dimension embedding

For enclosing unit vectors let

$$
c_{ij}=\sqrt{\frac{1+\langle u_i,u_j\rangle}{2}},\qquad
\mathcal E(u,x)=\sum_{i<j}x_i x_jc_{ij}.
$$

`Angular.general_energy_le` proves
`E ≤ (N-2)/2 Σ xᵢ²` for `N ≥ 2`. For `N ≥ 4`, distinct unit directions,
and a nonzero weight vector, `general_energy_lt` is strict. Absolute values
give the corresponding statements for arbitrary real weights.

Fix positive weights and maximize over the compact set of actual enclosing
unit configurations in the given ambient space. If the configuration is
affinely independent and its barycentric coefficients are positive, work
in the linear span `F` of the directions. Its dimension `d` is at least
`N-1 ≥ 3`. A span representation of a variation vector can be adjusted by
the balancing relation to make its coefficients sum to zero; this supplies
feasible normalized translations.

For the normalized common shift, the trace of the second derivative of a
single angular factor is

$$
\frac{(1-s)(2d-5-s)}{4c},\qquad s=\langle u_i,u_j\rangle,
\quad c=\sqrt{(1+s)/2}.
$$

Distinctness gives `s<1`, and the positive affine relation excludes
antipodal pairs. The trace is positive. A local maximum would have all
directional second derivatives nonpositive, a contradiction.

Every remaining maximizer has a nonnegative balancing relation with a zero
coefficient. For an affine dependence, subtract a suitable multiple of a
zero-sum dependence until one coefficient first vanishes. Delete that one
index. The remaining `n=N-1` directions enclose zero, so induction applies.
Writing `A=Σ xᵢ²` on that prefix and `B=Σ xᵢcᵢN`, the column estimate gives
`B² ≤ (n-1)A`. The entire cross-term estimate is

$$
2yB\leq A+(n-1)y^2,
$$

obtained from `(B-(n-1)y)² ≥ 0`. Distinct directions make the column bound
strict. If a weight vanishes, delete it and use strict pairwise AM–GM on
the remaining distinct directions. No Perron-vector theorem or enumeration
of partitions is needed.

Sources: `AngularGeneralFinite`, `AngularGeneralBoundary`,
`AngularGeneralVariation`, and [AngularGeneral](../ShieldsKazarinoff/AngularGeneral.lean).

## 3. Actual closed segments and sharpness

For nonzero radii, bisector witnesses give

$$
\operatorname{dist}(0,[V_i,V_j])\leq
\sqrt{|V_i||V_j|}\,c_{ij}.
$$

The angular inequality applies with weights `|aᵢ|√|Vᵢ|`. Strictness either
comes from distinct directions or from a pair of distinct vertices on the
same ray. If a vertex equals the observation point, all edges incident to
it have zero distance. Delete that row and column and sum the elementary
weighted endpoint estimate over the remaining pairs. This branch does not
assume that the remaining directions enclose zero.

For sharpness in `ℝ^n`, set

$$
T=(1,\ldots,1),\quad W_i=ne_i-T,\quad
V_i=T+\varepsilon W_i\ (1\leq i\leq n),\quad
V_{n+1}=-\varepsilon T.
$$

For every `ε>0` these vertices are affinely independent. The origin has
positive barycentric coefficients `ε/[n(1+ε)]` on each base vertex and
`1/(1+ε)` at the last vertex. The source constructs continuous barycentric
coordinates in a neighborhood of the origin, proving actual interior
membership. All base edges have distance at least `‖T‖`, whereas

$$
D_0\leq n\|T\|+\varepsilon C_n,
\qquad C_n=\sum_i\|W_i\|+\|T\|>0.
$$

For any `c<(n-1)/2`, a sufficiently small explicitly bounded positive
`ε` gives `cD₀<D₁`. This yields `vertex_edge_bound_general_iff`.
Source: [ShieldsVertexGeneralSharpness](../ShieldsKazarinoff/ShieldsVertexGeneralSharpness.lean).

## 4. Closed facets and boundary strengthening

The input is an actual full-dimensional simplex. Its affine basis and
barycentric coordinates are constructed from affine independence and the
dimension equation. A positive facet distance supplies the unit vector
toward its actual nearest point. A zero facet distance uses the outward
affine-coordinate normal. A ray-exit argument proves enclosure; the same
geometry proves pairwise distinctness.

If `hᵢ` is the facet distance and `qᵢⱼ` the distance to the closed common
ridge, the two-halfspace estimate is

$$
q_{ij}\geq h_i+h_j-c_{ij}\sqrt{h_i h_j}.
$$

Summing and applying the strict angular estimate gives
`Σqᵢⱼ > N/2 Σhᵢ`, including all zero-height patterns.

There is also a support-sensitive bound. If `s` of the facet distances are
positive, then

$$
\sum_{i<j}q_{ij}>
\left(N-\frac{s+1}{2}\right)\sum_i h_i.
$$

For `s≥2`, restrict the angular energy to active indices and use strict
pairwise AM–GM. For `s=1`, all incident ridge distances are at least the
positive facet distance. Equality on every such ridge would put the unique
facet nearest point in their empty common intersection; at least one is
strict. The positive-height indices are identified with the positive
barycentric coordinates. On a tetrahedron edge interior this gives `5/2`;
at a vertex it gives `3`. Sharpness of this boundary hierarchy is not part
of the new formalization.

Sources: `SimplexGeneralCoordinates`, `SimplexGeneralProjection`,
`SimplexGeneralGeometry`, and
[ShieldsFacetGeneralBoundary](../ShieldsKazarinoff/ShieldsFacetGeneralBoundary.lean).

## 5. Converse classification at a geometric median

For `N≥3`, `2≤m<N`, an actual geometric median `P`, and `R=Σ|Vᵢ-P|>0`,
`Median.geometricMedian_equality_iff_regular` states

$$
E_m=\frac{\binom Nm}{N}\sqrt{\frac{N-m}{m(N-1)}}R
\quad\Longleftrightarrow\quad
\langle V_i-P,V_j-P\rangle=
\begin{cases}
(R/N)^2,&i=j,\\
-(R/N)^2/(N-1),&i\ne j.
\end{cases}
$$

No distinctness or affine-independence assumption is used in the necessity
direction. The balancing directions come from the genuine minimizing
property already proved in `MedianBalance`.

The equality argument keeps every intermediate bound:

1. Equality of the final finite sum forces each face bound and each
   positive-radius conditional bound to be an equality.
2. The finite variance identity forces the norm of every containing
   direction-sum to equal the same positive value.
3. A zero-radius vertex would make a containing face distance zero while
   its saturated upper bound is positive. Hence all radii are positive.
4. Equality in the arithmetic-harmonic mean inequality makes all radii
   equal to `R/N`.
5. Every face centroid is an actual closest point of that closed face.
   Its projection inequalities give the required orthogonality equations.
6. For `m=2`, equal pair-sum norms determine the off-diagonal Gram entries.
   For `m≥3`, compare subsets differing in one index. All fixed-size subset
   sums of each Gram-row difference vanish, so every entry vanishes.
   The zero vector sum then fixes the common Gram entry to `-1/(N-1)`.

Step 5 is essential when `m=N-1`: equal subset-sum norms alone hold for
every balanced unit family at that size and would not classify equality.

`geometricMedian_equality_iff_coincident_or_regular` includes the degenerate
alternative `Vᵢ=P` for every index. `geometricMedian_equality_all_levels`
shows that equality at one admissible size forces equality at all sizes.

The additional [dimension module](../ShieldsKazarinoff/MedianEqualityDimension.lean)
derives affine independence directly from the positive regular Gram matrix:
take inner products of a zero-sum affine relation with each centered vertex.
Each coefficient is multiplied by the positive difference between a diagonal
and an off-diagonal Gram entry, and must vanish. Hence equality has affine
dimension exactly `N-1`, requires ambient dimension at least `N-1`, and is
impossible for positive total radius in smaller dimension. The source states
the corresponding strict hierarchy theorem.

Sources: `MedianEqualityFinite`, `MedianEqualitySaturation`,
`MedianEqualityFaces`, and [MedianEquality](../ShieldsKazarinoff/MedianEquality.lean).

## 6. Scope remaining outside this draft

The exact weighted angular maximum, the optimal universal codimension-two
coefficient, the boundary sharpness constructions, and the higher-dimensional
edge-observation vertex–facet theorem are not supplied by this extension.
The explicit general median sharpness model remains in `ℝ^N`; this is not a
new formalized isometric realization in `ℝ^(N-1)`. The vertex–edge sharpness
family above does live in its actual dimension `n`.

All source files require a later elaboration and kernel-checking pass.
