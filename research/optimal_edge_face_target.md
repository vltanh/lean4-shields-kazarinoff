# PR #3: determine the optimal edge–face coefficient

Research and uncompiled Lean draft, updated 2026-12-13. This work improves
PR #2's unrestricted `2.03` inequality to **`9/4 = 2.25`**. The
unrestricted optimum is **not yet determined**.

**Latest exact certificates.** Six [angle criteria](five_halves_angle_certificates.md)
now give the sharp `5/2` inequality for every height vector. They include
two incident products at most `-29/35`, two disjoint products at most
`-7/9`, and star, path, and all-obtuse criteria. The new geometric Lean
draft proves their allocation-to-closed-face application. The incident
criterion covers the exact shape that refuted the earlier smallest-pivot
proposal; no claim is made that the criteria cover every shape.

The [tied-minimum theorem](tied_minimum_obtuse.md) completely settles
all-obtuse normal bases with a repeated smallest balancing weight:
their reciprocal sum is at least `3(3+sqrt(3))/sqrt(2)>10`, with equality
classified. The [sharp normalized height bound](support_three_height_comparability.md)
also gives `max h_i/min h_i < 15-2sqrt(34)` in the contracted three-height
scalar reduction. Both are hand proofs; neither closes the remaining
unique-minimum normal class or the three-height comparison inequality.

A further [complete all-height class](all_obtuse_row_reduction.md) has a
minimum-weight normal orthogonal to two others, with all six products
nonpositive. The attached row and both
[orthogonal rows](pendant_pivot_orthogonal_row.md) now have analytic
certificates. This includes every connected tree of strictly negative
normal products. The generic direct-cap and hub-pendant boundary
configurations remain unresolved in this sufficient-certificate approach.
The [boundary-descent note](obtuse_row_boundary_descent.md) proves the
opposite-core-cap descent and records the remaining direct-cap stationary
equations, with their constraint qualification and forced ordering.

The [independent-variation note](independent_variation_obstructions.md)
also supplies a larger second-variation matrix and the complete cubic on
the regular fixed-pair-norm null family. These are exact local conditions
and an explicit regular descent, not a classification of all critical
points. The global bracket below is unchanged.

**Latest global result.** A [compactness proof](uniform_gap_above_nine_quarters.md)
now gives the strict bracket **`9/4 < kappa <= 5/2`**, with a complete
[uncompiled Lean source proof](strict_interval_lean_proof.md). It proves
that a single coefficient larger than `9/4` works universally, without
calculating that coefficient. The explicit numerical lower bound remains
`9/4`. The source includes the exhaustive strict normal theorem, compactness,
and actual closed-edge transfer; no Lean compiler or kernel check has run.
The unrestricted `5/2` target is still open.

**New sharp region.** The [reciprocal-cut theorem](reciprocal_cut_reduction.md)
proves `5/2` for arbitrary heights whenever
`R=1/d_12+1/d_13+1/d_14 >= 10`, for normalized balancing weights.
The proof includes all lower and upper minimizing strata, with an
explicit polynomial certificate for the last boundary case. It is an
analytic theorem, not a completed Lean formalization. Any remaining
normal counterexample has `R<10`, all three denominators in `(1/5,1/2)`,
and their sum greater than `9/10`.

Two additional [all-height geometric regions](reciprocal_cut_reduction.md)
have explicit `5/2` certificates: a normal pair of inner product at most
`-23/25`, and an obtuse star with sufficiently small pivot balancing weight.
The first has a geometric Lean draft. The
[three-height scalar reduction](support_three_scalar_exclusion.md) has
new contraction and rational-bound source lemmas, but its remaining
compact positivity assertion has not been proved. The
[boundary note](reciprocal_cut_boundary.md) supplies the complete boundary
estimates used in the reciprocal-cut theorem.

**2026-12-13 update.** The `5/2` inequality now has a complete analytic
proof for every full positive normal basis whose balancing coefficients
occur in two equal pairs, with arbitrary nonnegative heights. The proof
uses a justified height averaging and pair-plane symmetrization; it does
not assume that a general minimum has this symmetry. The fixed-core
smallest-pivot proposal has been refuted by an exact example. The global
explicit numerical bracket remains `[9/4,5/2]`; the newer compactness
argument excludes its lower endpoint.

**Further global reduction.** A complete analytic argument now shows that
the optimal coefficient is the same for closed-facet distances and for
supporting-plane distances, keeping the actual closed-edge numerator.
The [new transfer proof](generic_geometry.md) handles both interior and
facet-boundary observation points. A small vertex-distance penalty supplies
compactness, so the argument does not assume the unpenalized infimum is
attained. The unrestricted supporting-plane `5/2` inequality is still
unproved; this transfer alone does not improve the numerical bracket.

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

The new uniform-gap theorem and explicit upper obstruction give

$$
\boxed{\frac94<\kappa\leq\frac52.}
$$

The proposed optimal value is `5/2`. To establish it, the remaining task is
the unrestricted lower inequality `E ≥ (5/2) F`. The stronger expected
statement is strict for every nondegenerate tetrahedron. Neither statement
is asserted proved in this PR.

The source defines `optimalCoefficient` as the supremum of all valid
universal coefficients. It proves that this supremum is itself a valid
weak coefficient, that the admissible coefficients are exactly the interval
ending there, and that determining it as `5/2` is equivalent to the stated
open lower target. Those structural facts do not resolve the target.

## 2. New exact upper obstruction, including interior points

For `0<ε<1/2`, use

$$
A=(-1/\varepsilon,0,0),\quad B=(1/\varepsilon,0,0),\quad
C=(0,-\varepsilon,1),\quad D=(0,\varepsilon,1),\quad
P=(0,0,\varepsilon).
$$

The four vertices are affinely independent. The barycentric coordinates of
`P` are `((1-ε)/2,(1-ε)/2,ε/2,ε/2)`, all positive. The Lean draft also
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
positive. The existing support-sensitive lower theorem gives
`E>(5/2)F`. At a vertex the stronger bound is `E>3F`.

Observe the same family above at `P=0`, in the interior of `AB`. Exactly
two facet distances are positive. Elementary witnesses yield
`E≤5+4ε` and `F≥2-2ε`, ruling out every coefficient above `5/2` on this
restricted domain. Thus the edge/vertex-domain optimum is now exactly
`5/2`, although the unrestricted optimum remains open.

The formal condition uses the cardinality of `positiveFacetIndices`. PR #2
identifies that set with positive barycentric support, so this is a genuine
geometric restriction and not an extra inequality certificate.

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

## 5. New unrestricted lower bound: 9/4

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
is a premise. The public Lean draft theorem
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

No numerical search is used as a proof of the unrestricted target.

The [new geometric closure note](global_geometric_closure.md) proves `5/2`
whenever the four normals admit an enclosing pair or enclosing triple.
This includes every coplanar enclosing configuration and an enclosing
triple with an arbitrary, possibly oblique, fourth normal. For the oblique
case, an explicit matrix positivity argument reduces to printed polynomial
identities with nonnegative coefficients on two cones. Their polynomial
component is also included as an uncompiled Lean draft.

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
sufficient proposal that is now **refuted** by the exact example in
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

There is now a separate exact geometric reduction. For each `0<C<=5/2`,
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
The new equivalence does not identify distances to closed edges with
distances to their supporting lines or with the two-halfspace distances.
The proof also transfers a mixed numerator `aE+bR`, with nonnegative
`a,b` not both zero, for every `0<C<=(5/2)a+2sqrt(2)b`.
This is an established transfer range, not the claimed optimal value
for a mixed numerator; see Section 13 of the same note.

## 7. Source map and status

| File | Scope |
|---|---|
| [OptimalEdgeFaceSharpness](../ShieldsKazarinoff/OptimalEdgeFaceSharpness.lean) | Explicit strictly interior obstruction to every `c>5/2` |
| [OptimalEdgeFaceSharpnessBoundary](../ShieldsKazarinoff/OptimalEdgeFaceSharpnessBoundary.lean) | Exact edge/vertex-domain optimum |
| [OptimalEdgeFace](../ShieldsKazarinoff/OptimalEdgeFace.lean) | Genuine optimal coefficient, bracket, interior/closed equivalence, and explicitly open target definitions |
| [ShieldsFacetNineQuarters](../ShieldsKazarinoff/ShieldsFacetNineQuarters.lean) | Unrestricted `9/4` theorem for the actual closed tetrahedron |
| [OptimalEdgeFaceStrict](../ShieldsKazarinoff/OptimalEdgeFaceStrict.lean) | Complete uncompiled source proof of `9/4 < κ ≤ 5/2`, discharging every normal and compactness premise |
| [NineQuartersCuts](../ShieldsKazarinoff/NineQuartersCuts.lean) | All four scalar cut classes and their exact ordered-height assembly |
| [NineQuartersGeometry](../ShieldsKazarinoff/NineQuartersGeometry.lean) | Actual dual pair vectors, positive denominators, and permutation identities |
| [Hlawka](../ShieldsKazarinoff/Hlawka.lean) | Classical algebraic norm inequality and balanced-normal form |
| [EnclosingTrianglePolynomial](../ShieldsKazarinoff/EnclosingTrianglePolynomial.lean) | Explicit polynomial component of the normal-boundary `5/2` hand proof |
| [EdgeFaceTransferAlgebra](../ShieldsKazarinoff/EdgeFaceTransferAlgebra.lean) | Endpoint displacement and exact two-by-two Gram obstruction; scalar component only |
| [Unrestricted 9/4 hand proof](edge_face_nine_quarters.md) | Complete new global lower-bound argument |
| [Normal-boundary 5/2 proof](global_geometric_closure.md) | Coplanar normals and an enclosing triple with arbitrary fourth normal |
| [Two-pair theorem](two_pair_five_halves.md) | Complete sharp `5/2` proof for independent pair tilts and paired heights, with actual tetrahedral realization |
| [Paired-weight symmetrization](paired_weight_five_halves.md) | Arbitrary heights and pair-plane angles under paired balancing coefficients; polar reformulation and exact edge-relaxation audit |
| [Edge-numerator closed-face transfer](generic_geometry.md) | Complete analytic transfer to supporting face planes, with actual closed edges, compactness, and facet-boundary observation points |
| [Exact certificate counterexamples](certificate_counterexamples.md) | Refutation of the fixed-core proposal and of the five-witness union; explicit repair of the first configuration |
| [Sharpness proof](optimal_edge_face_sharpness.md) | Full elementary construction and estimates |
| [Halfspace attack](optimal_halfspace_attack.md) | Exact pair formulas and analytical barriers |
| [Geometric attack](optimal_geometry_attack.md) | Hand proof for an axial family, exact failed-shortcut example, and exhaustive projection-support reduction with unresolved cases |

All Lean files remain uncompiled. No Lean, Lake, elaboration, build, tests,
or CI were run. The strict interval `9/4 < κ ≤ 5/2` has a complete hand
proof and source draft, without kernel verification. Its elementary
zero-weight argument avoids the full normal-boundary theorem. The `5/2` normal-boundary
geometric assembly remains a hand proof, with its polynomial component
drafted separately. The new two-pair theorem and paired-weight
symmetrization are analytic research proofs, not additional Lean
declarations. The new edge-numerator transfer is also a hand proof;
`EdgeFaceTransferAlgebra.lean` drafts only its endpoint Gram component.
Neither the new source nor the attack notes claim
an independently checked resolution of the unrestricted sharp problem.

## 8. Literature scope

[Klee's K18](https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=54)
explicitly lists the edge–face question `D1>2D2` separately from the
vertex–face question `D0>sqrt(8)D2`. This PR concerns the best coefficient
in the former inequality. These two optimization problems must not be
conflated.

Targeted searches for Shields, tetrahedron edge/face distances, and `5/2`
did not locate a primary-source proof of the proposed unrestricted sharp
coefficient. That search result is not a claim that none exists. Historical
priority remains provisional. The earlier repository's literature audit
and attribution remain in force; no new priority claim is made here.

The Hlawka inequality is classical. The elementary algebraic proof used
in the new source is reproduced in Marinescu and Niculescu,
[A New Look at the Hornich–Hlawka Inequality](https://doi.org/10.1007/s00025-025-02464-9)
(2025), §1. Its use here does not imply a novelty claim for the resulting
constant without a separate historical comparison.
