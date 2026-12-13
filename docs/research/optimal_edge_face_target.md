# The optimal tetrahedral edge-to-facet coefficient

The optimal unrestricted edge-to-facet coefficient satisfies `9/4 < κ ≤ 5/2`. Compactness supplies an existential uniform gap above the explicit lower coefficient `9/4`. The exact unrestricted value remains open. [Strict interval](strict_interval_lean_proof.md) · [Interior and boundary examples](optimal_edge_face_sharpness.md)

Explicit sufficient conditions for `5/2` include [angle criteria](five_halves_angle_certificates.md), large [reciprocal sums](reciprocal_cut_reduction.md), [tied minimum weights](tied_minimum_obtuse.md), and [orthogonal rows](pendant_pivot_orthogonal_row.md). The [boundary descents](obtuse_row_boundary_descent.md) and [normal variations](independent_variation_obstructions.md) constrain the remaining stationary configurations. The [height comparison](support_three_height_comparability.md) controls the contracted three-height scalar problem.

## 1. Exact question

For a nondegenerate tetrahedron `T` and `P` in its closed convex hull, set

$$
E(T,P)=\sum_{e\text{ an edge}}\operatorname{dist}(P,e),\qquad
F(T,P)=\sum_{f\text{ a facet}}\operatorname{dist}(P,f).
$$

Distances are to actual closed segments and triangles. The facet sum is
positive throughout the closed nondegenerate tetrahedron. We seek

$$
\kappa=\inf_{T,P}\frac{E(T,P)}{F(T,P)}.
$$

The uniform-gap theorem and explicit upper obstruction give

$$
\boxed{\frac94<\kappa\leq\frac52.}
$$

The proposed optimal value is `5/2`. To establish it, the remaining task is
the unrestricted lower inequality `E ≥ (5/2) F`. The stronger expected
statement is strict for every nondegenerate tetrahedron.

The source defines `optimalCoefficient` as the supremum of all valid
universal coefficients. It proves that this supremum is itself a valid
weak coefficient, that the admissible coefficients are exactly the interval
ending there, and that determining it as `5/2` is equivalent to the stated
open lower target.

## 2. Exact upper obstruction, including interior points

For `0<ε<1/2`, use

$$
A=(-1/\varepsilon,0,0),\quad B=(1/\varepsilon,0,0),\quad
C=(0,-\varepsilon,1),\quad D=(0,\varepsilon,1),\quad
P=(0,0,\varepsilon).
$$

The four vertices are affinely independent. The barycentric coordinates of
`P` are `((1-ε)/2,(1-ε)/2,ε/2,ε/2)`, all positive. The Lean proof
constructs continuous barycentric coordinates near `P`, proving interior
membership directly.

The two opposite edges `AB` and `CD` have distance at most `ε` and `1-ε`.
For each of the other four edges, its top endpoint is at distance
`sqrt(ε²+(1-ε)²) ≤ 1`. Hence `E≤5`.

The opposite faces `BCD` and `ACD` lie respectively in the planes
`εx+z=1` and `-εx+z=1`. Cauchy–Schwarz applied to the two functionals gives

$$
F\geq\frac{2(1-\varepsilon)}{\sqrt{1+\varepsilon^2}}
\geq\frac{2(1-\varepsilon)}{1+\varepsilon}
\geq2-4\varepsilon.
$$

For every `c>5/2`, choose

$$
0<\varepsilon<\min\left(\frac12,\frac{2c-5}{4c}\right).
$$

Then `cF>5≥E`. Thus no larger coefficient works, even if the domain only
allows strictly interior points. This is a quantified construction, with
no numerical limit or external computation in the proof.

## 3. A complete optimum on the edge and vertex domain

When the point lies on an edge, at most two closed-facet distances are
positive. The support-sensitive lower theorem gives
`E>(5/2)F`. At a vertex the stronger bound is `E>3F`.

Observe the same family above at `P=0`, in the interior of `AB`. Exactly
two facet distances are positive. Elementary witnesses yield
`E≤5+4ε` and `F≥2-2ε`, ruling out every coefficient above `5/2` on this
restricted domain. Thus the edge/vertex-domain optimum is exactly
`5/2`, although the unrestricted optimum remains open.

`positiveFacetIndices` equals the positive barycentric support.

## 4. Boundary and interior have the same universal weak coefficient

For a fixed nondegenerate tetrahedron, `E(P)` and `F(P)` are continuous.
Its interior is dense in its closed convex hull. Therefore any weak
coefficient valid at every strictly interior point of every tetrahedron
extends to the boundary by continuity. The two universal weak optimization
problems have the same answer.

This does **not** mean a minimum for a fixed tetrahedron occurs on its
boundary. The regular tetrahedron has an interior local minimum at its
center. A proof that simply moves an arbitrary observation point to the
boundary would require an additional argument that is presently missing.

## 5. Unrestricted lower bound: 9/4

The [complete analytic proof](edge_face_nine_quarters.md) establishes
`E ≥ (9/4) F` on the entire closed tetrahedron. It has three main steps.

1. Normalize a balancing relation of the four unit nearest-facet normals:
   `sum alpha_i = 1` and `sum alpha_i u_i = 0`. Opposite pairs have equal
   norm denominators `d_1,d_2,d_3`. An explicit algebraic form of Hlawka's
   inequality gives `d_1+d_2+d_3 ≤ 1`.
2. For each pair, both the original and swapped balancing coefficients
   give genuine unit dual vectors. Their larger evaluation bounds the
   corresponding edge distance below. Four elementary scalar inequalities
   prove the required lower bound on every nonempty indicator-height set.
3. Order the four arbitrary nonnegative heights. Their exact decomposition
   into four nested indicator sets transfers the cut bounds to all heights.

The argument uses exact norm identities, Cauchy–Schwarz, and elementary
square-root estimates. No interval search or external verification program
is a premise. The Lean theorem
`shields_edge_face_nine_quarters` derives the bound from the actual geometric
hypotheses; it does not assume the scalar cuts or a final inequality certificate.

## 6. The remaining 5/2 target and its boundaries

Actual nearest points of closed facets supply enclosing unit normals
`u_i` and facet heights `h_i≥0`. For each complementary edge, the closed-edge
distance dominates the least norm of a point satisfying the two associated
halfspace inequalities. A sufficient abstract target is

$$
\sum_{i<j}q_{ij}\geq\frac52\sum_i h_i,
\qquad
q_{ij}=\min\{\|z\|:\langle u_i,z\rangle\geq h_i,
\ \langle u_j,z\rangle\geq h_j\}.
$$

The pair intersections must be nonempty; empty intersections have infinite
distance in this mathematical formulation. One must not use Lean's
real-valued `Metric.infDist` on an empty set as if it were infinity.

The case with at most two positive heights is elementary. A counterexample
to `5/2`, if one exists, must therefore involve three or four positive
facet heights. The separate attack notes record the exact pair formula,
finite projection-support reductions, and failures of tempting relaxations.
In particular, a restricted balancing-weight dual certificate fails even
for a full-dimensional positive basis. This refutes that proof method,
not the proposed inequality.

The [new geometric closure note](global_geometric_closure.md) proves `5/2`
whenever the four normals admit an enclosing pair or enclosing triple.
This includes every coplanar enclosing configuration and an enclosing
triple with an arbitrary, possibly oblique, fourth normal. For the oblique
case, an explicit matrix positivity argument reduces to printed polynomial
identities with nonnegative coefficients on two cones. Their polynomial
component is also included as Lean.

Thus the abstract target is still open only for four normals spanning
three dimensions and strictly enclosing zero, with three or four positive
heights. This is a boundary in **normal-configuration space**. It must not
be confused with the observation point lying on a tetrahedron face;
the latter can still produce a full-dimensional positive normal basis.

The earlier geometric attack note proves the strict `5/2` inequality for a complete
two-parameter family with three equivalent side normals and an axial
fourth normal. Its hand proof uses Cauchy–Schwarz and an explicit cubic
polynomial identity. It also gives an exhaustive Gram-matrix and
projection-support reduction with `3^6 7^4 = 1,750,329` raw support
assignments. Those polynomial cases remain undispatched; the reduction is
not a certified enumeration or an unrestricted proof.

The [full-dimensional attack note](global_halfspace_closure.md) records
the critical-point equations and their remaining compatibility gap. It
also gives an exact nondegenerate configuration showing that the fifteen
cut certificates used for `9/4` cannot all be upgraded to `5/2`, even after
imposing the exact squared-norm identity. This is an obstruction to that
proof route, not a counterexample to the proposed geometric inequality.
The [dual-certificate note](global_challenge.md) records a fixed-core
sufficient proposal that is **refuted** by the exact example in
[`certificate_counterexamples.md`](certificate_counterexamples.md). Even the union of endpoint, bisector,
original-balance, and swapped-balance witnesses can fall short. These
are failures of restricted certificates, not geometric counterexamples.

There is a complete new theorem for paired balancing coefficients:
if `alpha(u1+u2)+beta(u3+u4)=0` with `alpha,beta>0`, the normals span
three dimensions, and the height sum is positive, then `Q>(5/2)H`.
The [symmetrization proof](paired_weight_five_halves.md) includes arbitrary initial
heights and arbitrary angle between the pair planes, and reduces to the
[sharp two-pair theorem](two_pair_five_halves.md). At a full stationary
point, equal heights also force regularity, whose ratio is larger than
`5/2`. No argument yet reduces a generic unequal-height, unequal-weight
minimum to either of these proved cases.

There is a separate exact geometric reduction. For each `0<C<=5/2`,
a universal inequality `E>=C H_pl` with actual closed edges and supporting
face planes is equivalent to `E>=C H_cl` with actual closed facets.
Its proof minimizes `(E+epsilon R)/H_cl`, where `R` is the vertex-distance
sum. The positive penalty bounds every vertex after `H_cl=1` normalization.
Off-diagonal stress identities and an endpoint-valid Gram obstruction
force every positive facet foot to be interior at a minimizing configuration.
This includes a point in the relative interior of a facet, using its inward
one-sided derivative. Degenerate configurations and edge/vertex observation
points have at most two positive facet distances and already satisfy `5/2`.
See [the complete proof](generic_geometry.md), Sections 8–11.

The two-halfspace target above remains a sufficient, stronger relaxation.
The equivalence does not identify distances to closed edges with
distances to their supporting lines or with the two-halfspace distances.
The proof also transfers a mixed numerator `aE+bR`, with nonnegative
`a,b` not both zero, for every `0<C<=(5/2)a+2sqrt(2)b`.
This is an established transfer range, not the claimed optimal value
for a mixed numerator; see Section 13 of the same note.

## 7. Source map and status

| File | Scope |
|---|---|
| [OptimalEdgeFaceSharpness](../../ShieldsKazarinoff/OptimalEdgeFaceSharpness.lean) | Explicit strictly interior obstruction to every `c>5/2` |
| [OptimalEdgeFaceSharpnessBoundary](../../ShieldsKazarinoff/OptimalEdgeFaceSharpnessBoundary.lean) | Exact edge/vertex-domain optimum |
| [OptimalEdgeFace](../../ShieldsKazarinoff/OptimalEdgeFace.lean) | Genuine optimal coefficient, bracket, interior/closed equivalence, and explicitly open target definitions |
| [ShieldsFacetNineQuarters](../../ShieldsKazarinoff/ShieldsFacetNineQuarters.lean) | Unrestricted `9/4` theorem for the actual closed tetrahedron |
| [OptimalEdgeFaceStrict](../../ShieldsKazarinoff/OptimalEdgeFaceStrict.lean) | Lean proof of `9/4 < κ ≤ 5/2`, discharging every normal and compactness premise |
| [NineQuartersCuts](../../ShieldsKazarinoff/NineQuartersCuts.lean) | All four scalar cut classes and their exact ordered-height assembly |
| [NineQuartersGeometry](../../ShieldsKazarinoff/NineQuartersGeometry.lean) | Actual dual pair vectors, positive denominators, and permutation identities |
| [Hlawka](../../ShieldsKazarinoff/Hlawka.lean) | Classical algebraic norm inequality and balanced-normal form |
| [EnclosingTrianglePolynomial](../../ShieldsKazarinoff/EnclosingTrianglePolynomial.lean) | Explicit polynomial component of the normal-boundary `5/2` hand proof |
| [EdgeFaceTransferAlgebra](../../ShieldsKazarinoff/EdgeFaceTransferAlgebra.lean) | Endpoint displacement and exact two-by-two Gram obstruction; scalar component only |
| [Unrestricted 9/4 hand proof](edge_face_nine_quarters.md) | Complete global lower-bound argument |
| [Normal-boundary 5/2 proof](global_geometric_closure.md) | Coplanar normals and an enclosing triple with arbitrary fourth normal |
| [Two-pair theorem](two_pair_five_halves.md) | Complete sharp `5/2` proof for independent pair tilts and paired heights, with actual tetrahedral realization |
| [Paired-weight symmetrization](paired_weight_five_halves.md) | Arbitrary heights and pair-plane angles under paired balancing coefficients; polar reformulation and exact edge-relaxation audit |
| [Edge-numerator closed-face transfer](generic_geometry.md) | Complete analytic transfer to supporting face planes, with actual closed edges, compactness, and facet-boundary observation points |
| [Exact certificate counterexamples](certificate_counterexamples.md) | Refutation of the fixed-core proposal and of the five-witness union; explicit repair of the first configuration |
| [Sharpness proof](optimal_edge_face_sharpness.md) | Full elementary construction and estimates |
| [Halfspace attack](optimal_halfspace_attack.md) | Exact pair formulas and analytical barriers |
| [Geometric attack](optimal_geometry_attack.md) | Hand proof for an axial family, exact failed-shortcut example, and exhaustive projection-support reduction with unresolved cases |

The zero-weight proof in `NineQuartersZeroWeight` suffices for the strict interval. The normal-boundary five-halves proof uses a polynomial certificate formalized in `EnclosingTrianglePolynomial`. The full edge-numerator transfer, paired-weight symmetrization, and two-pair classification are presented as analytic proofs in the linked notes.

## 8. Literature scope

[Klee's K18](https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=54)
lists the edge-to-face inequality `D1>2D2` and the vertex-to-face inequality `D0>sqrt(8)D2` as separate questions. The [literature survey](../prior-work.md) discusses the vertex-to-facet results and related work.

The Hlawka inequality is classical. The elementary algebraic proof used
in the source is reproduced in Marinescu and Niculescu,
[A New Look at the Hornich–Hlawka Inequality](https://doi.org/10.1007/s00025-025-02464-9)
(2025), §1. Its use here does not imply a novelty claim for the resulting
constant without a separate historical comparison.
