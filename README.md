# Shields–Kazarinoff geometry

Research drafts for the distance inequalities in Klee's problem K18 and their generalizations to simplices and finite point sets. All face distances in our geometric statements are distances to **closed faces**, not just their supporting planes.

## Status (2026-12-13)

**PR #3 work: the optimal edge–face coefficient.** The target is `5/2`,
with current analytic and uncompiled Lean draft bracket **`9/4 < κ ≤ 5/2`**.
The explicit unrestricted coefficient is `9/4 = 2.25`. The complete
[strict-interval source](ShieldsKazarinoff/OptimalEdgeFaceStrict.lean)
also proves a uniform positive improvement above `9/4` by compactness,
without specifying its size. No Lean compilation or kernel check has run.
Explicit strictly interior examples rule out every
coefficient above `5/2`, which is proved optimal on the edge/vertex observation
domain. A separate hand proof establishes `5/2` for every boundary
configuration of the enclosing normals. The unrestricted `5/2` lower
inequality remains open for full-dimensional positive normal bases. See the
[exact target, new results, and remaining gap](research/optimal_edge_face_target.md).

**Latest progress:** the strict interval now has a complete source proof,
including zero balancing weights, repeated and antipodal normals,
compactness, and actual closed-edge transfer. The
[proof guide](research/strict_interval_lean_proof.md) gives the full
dependency chain and a shorter elementary boundary argument.

Six [explicit angle criteria](research/five_halves_angle_certificates.md)
now prove `5/2` for arbitrary heights by rational pair allocations. These
include two incident products at most `-29/35`, two disjoint products at
most `-7/9`, and additional star, path, and all-obtuse regions. Their
geometric Lean draft reaches actual closed edges and facets. The incident
criterion also covers the exact shape that defeated the earlier
smallest-pivot certificate. The unrestricted target remains open.

The [uniform-gap proof](research/uniform_gap_above_nine_quarters.md)
uses a compact family of six bounded feasible edge vectors. The minimum
cannot attain `9/4`: positive weights on distinct non-antipodal directions
satisfy a strict rescaled cut bound, and all other cases reduce to an
elementary strict zero-weight bound. This source proof does not require
the stronger normal-boundary `5/2` theorem.
This proves that `9/4` is not the optimal constant; it does not identify a
larger numerical constant or prove `5/2`.

The [reciprocal-cut theorem](research/reciprocal_cut_reduction.md) now proves
`5/2` for arbitrary heights whenever the reciprocal sum of the three
normalized opposite-pair norms is at least `10`. Its analytic proof covers
every minimizing stratum, including abnormal multiplier points. Any
remaining normal counterexample has reciprocal sum below `10`, with all
three norms strictly between `1/5` and `1/2` and their sum above `9/10`.
This theorem is not yet formalized in Lean.

For all-obtuse normal bases, a [sharp reciprocal estimate](research/tied_minimum_obtuse.md)
proves `R >= 3(3+sqrt(3))/sqrt(2) > 10` whenever the smallest balancing
weight is attained twice. This settles that entire all-height class.
Any remaining all-obtuse basis therefore has a unique smallest weight.
The [pendant-minimum theorem](research/all_obtuse_row_reduction.md) also
settles every all-obtuse basis whose smallest-weight normal is orthogonal
to two others, including every tree of strictly negative normal products.
Its [orthogonal-row estimate](research/pendant_pivot_orthogonal_row.md)
is an explicit analytic proof. The remaining all-obtuse boundary analysis
is still incomplete.

There are also two new [explicit all-height regions](research/reciprocal_cut_reduction.md):
a normal pair with inner product at most `-23/25`, and an obtuse star whose
pivot balancing weight is at most one fifth of each other weight. The
near-antipodal case now has an uncompiled geometric Lean draft. The
[three-positive-height reduction](research/support_three_scalar_exclusion.md)
contracts the scalar necessary conditions to `sum r_i = kappa` and excludes
`max r_i >= 5/3`; its remaining bounded region is open. Its contraction and
rational radical bounds have source proofs, but the full reduction and
remaining positivity claim are not asserted formalized.
The new [height-comparability theorem](research/support_three_height_comparability.md)
sharpens that scalar reduction to `max h_i / min h_i < 15-2sqrt(34)`.
This concerns the contracted scalar heights; the remaining comparison
inequality is still open. A [larger stationary Hessian condition](research/independent_variation_obstructions.md)
and an explicit regular cubic give further exact local information.

**Global transfer:** the optimal edge–face coefficient is unchanged when
closed triangular facets are replaced by their supporting planes, while
the six edge distances remain distances to actual closed segments. The
[complete analytic transfer](research/generic_geometry.md) uses a small
vertex-distance penalty to obtain a compact minimum and eliminate every
partial facet projection, including when the observation point is on a
facet. It does not prove the remaining supporting-plane inequality at
`5/2`; the global bracket is unchanged. The endpoint Gram algebra has an
uncompiled Lean draft; the full new transfer remains a hand proof.
The same argument transfers a numerator `a D1 + b D0`, for `a,b>=0`,
through every coefficient `C <= (5/2)a + 2sqrt(2)b`; this is a transfer
range, not a determination of the mixed numerator's optimal coefficient.

The `5/2` bound is also proved analytically whenever the
positive balancing coefficients of the four normals occur in two equal
pairs, for arbitrary heights and arbitrary pair-plane angle. The proof
uses a valid symmetrization. The proposed fixed-core smallest-pivot
certificate is false; explicit counterexamples and a repair are recorded.
Neither result closes the generic full-dimensional case.

| Problem | Current status |
|---|---|
| K18(ii), Shields: vertex–edge | Complete analytic and uncompiled Lean drafts of `D1 < D0`, including boundary points, arbitrary real vertex weights, and optimality of the coefficient `1`. |
| K18(iii), Shields–Kazarinoff: edge–face | Complete analytic and uncompiled Lean drafts of `9/4 < κ ≤ 5/2`, including compactness and actual closed-edge/closed-facet transfer. The uniform lower improvement has unspecified size; the exact value remains open. |
| K18(i), Kazarinoff: vertex–face | Complete analytic proof draft of the sharp inequality `D0 > 2sqrt(2) D2`, for every point of every nondegenerate tetrahedron, including boundary points and distances to actual closed triangular faces. No computational proof dependency. |

**Start with the [complete unrestricted hand proof](research/unrestricted_hand_proof.md).** It contains all proof obligations in one document: the deficit norm theorem, explicit quadratic and polynomial estimates, the minimum-enclosing-ball construction, the classical circumcenter case, the closed-face transfer, strictness, and sharpness.

The proof no longer depends on Clark's interval verifier or the earlier 961-cell facet certificate. Software helped with discovery and checking printed algebraic identities; no program or computation is a premise of the proof. This remains a research proof draft, without independent human peer review or Lean kernel verification.

## Lean 4 source draft

The source draft now covers **all three original tetrahedral inequalities**,
with explicit scripts and no `sorry` or `admit` placeholders. It also contains
both higher-dimensional Shields inequalities, the all-face geometric-median
hierarchy with its converse equality classification, and centroid refinements.

- [All three inequalities together](ShieldsKazarinoff/Shields.lean).
- [Sharp vertex–face statements](ShieldsKazarinoff/Main.lean).
- [Shields vertex–edge theorem](ShieldsKazarinoff/ShieldsVertexEdge.lean) and [sharpness](ShieldsKazarinoff/ShieldsVertexSharpness.lean).
- [Shields edge–face theorem](ShieldsKazarinoff/ShieldsFacetBounds.lean).
- [Unrestricted 9/4 refinement](ShieldsKazarinoff/ShieldsFacetNineQuarters.lean), its [four cut inequalities](ShieldsKazarinoff/NineQuartersCuts.lean), [geometric certificates](ShieldsKazarinoff/NineQuartersGeometry.lean), and [Hlawka norm inequality](ShieldsKazarinoff/Hlawka.lean).
- [Strict optimal-value interval](ShieldsKazarinoff/OptimalEdgeFaceStrict.lean), [strict cut rescaling](ShieldsKazarinoff/NineQuartersStrictCuts.lean), [zero-weight proof](ShieldsKazarinoff/NineQuartersZeroWeight.lean), [exhaustive pointwise theorem](ShieldsKazarinoff/NineQuartersPointwise.lean), and [compactness with actual geometric transfer](ShieldsKazarinoff/NineQuartersCompact.lean).
- [Earlier strict 2.03 refinement](ShieldsKazarinoff/ShieldsFacetRefinement.lean) and its [elementary height lemma](ShieldsKazarinoff/ShieldsFacetHeight.lean).
- [Geometric-median hierarchy](ShieldsKazarinoff/MedianHierarchy.lean), [regular equality](ShieldsKazarinoff/MedianRegular.lean), and [explicit sharpness](ShieldsKazarinoff/MedianSharpness.lean).
- [Centroid variance refinement](ShieldsKazarinoff/CentroidEdges.lean).
- [Higher-dimensional public statements](ShieldsKazarinoff/ShieldsGeneral.lean).
- [All-cardinality angular theorem](ShieldsKazarinoff/AngularGeneral.lean), [vertex–edge inequality](ShieldsKazarinoff/ShieldsVertexGeneral.lean), and [sharpness in the actual dimension](ShieldsKazarinoff/ShieldsVertexGeneralSharpness.lean).
- [Closed codimension-two versus facet inequality](ShieldsKazarinoff/ShieldsFacetGeneral.lean) and [boundary strengthening](ShieldsKazarinoff/ShieldsFacetGeneralBoundary.lean).
- [Converse median equality classification](ShieldsKazarinoff/MedianEquality.lean).
- [Optimal edge–face coefficient and open target](ShieldsKazarinoff/OptimalEdgeFace.lean), [interior upper obstruction](ShieldsKazarinoff/OptimalEdgeFaceSharpness.lean), and [exact edge-domain optimum](ShieldsKazarinoff/OptimalEdgeFaceSharpnessBoundary.lean).
- [Explicit enclosing-triangle polynomial certificate](ShieldsKazarinoff/EnclosingTrianglePolynomial.lean): the polynomial component of the normal-boundary `5/2` hand proof; the matrix and geometric transfer are not yet drafted in Lean.
- [Endpoint Gram algebra](ShieldsKazarinoff/EdgeFaceTransferAlgebra.lean): the scalar obstruction used by the new edge-numerator transfer; the full transfer is not yet drafted in Lean.
- [Near-antipodal 5/2 theorem](ShieldsKazarinoff/NearAntipodalFiveHalves.lean): a geometric subcase for actual closed edges and facets, including arbitrary observation points satisfying the normal-angle condition.
- [Six explicit angle certificates](ShieldsKazarinoff/FiveHalvesAngleCertificates.lean): rational allocations, their norm bounds, and the complete geometric application to actual closed edges and facets.
- [Three-height scalar algebra](ShieldsKazarinoff/SupportThreeScalarAlgebra.lean): common-radius contraction, exact rational radical bounds, and the quadratic comparison consequence; the remaining positivity target is open.
- [Reciprocal-cut polynomial algebra](ShieldsKazarinoff/ReciprocalCutAlgebra.lean): the sum-of-squares identity and explicit `P >= 20` certificate for the final boundary case. The complete reciprocal-cut theorem remains a hand proof.
- [Formalization scope, module map, and verification status](FORMALIZATION_STATUS.md).
- [Complete source directory](ShieldsKazarinoff).
- [Project entry point](ShieldsKazarinoff.lean), [dependency pin](lakefile.toml), and [Lean toolchain](lean-toolchain).

The tetrahedral targets use `EuclideanSpace ℝ (Fin 3)`, affine independence of
the four vertices, convex hulls for the actual closed edges and triangular
faces, and `Metric.infDist`. All three strict inequalities include every
boundary point. Both the vertex–edge and vertex–face constants have explicit
interior sharpness families and characterizations of admissible constants.
The vertex-numerator supporting-plane/closed-face transfer equivalence
holds for `0 < c ≤ 2sqrt(2)`. The new edge-numerator transfer holds for
`0 < c ≤ 5/2` as an analytic proof, with only its endpoint Gram component
included in the Lean source.

**This is an uncompiled draft. No Lean compiler, Lake build, tests, or CI were
run.** Reading the scripts and auditing their structure does not establish
kernel acceptance. The higher-dimensional and converse statements below have
explicit source proofs, with geometric hypotheses rather than assumed
spectral or equality certificates.

## Higher-dimensional results now drafted

For an `n`-simplex, `n ≥ 3`, write `D_k` for the sum of distances to all its
closed `k`-dimensional faces. Every point in its closed convex hull satisfies

$$
D_1<\frac{n-1}{2}D_0,
\qquad
D_{n-2}>\frac{n+1}{2}D_{n-1}.
$$

The vertex–edge coefficient `(n-1)/2` is optimal, even for strictly interior
points; the explicit family lives in `ℝ^n`. The vertex–edge theorem also
holds for `N ≥ 4` distinct enclosing points without affine independence,
with coefficient `(N-2)/2`, and has a weak form for arbitrary real weights.
Optimality of the codimension-two coefficient `(n+1)/2` is not asserted.

If exactly `s` facet distances are positive, the additional bound is
`D_(n-2) > (n + 1 - (s+1)/2) D_(n-1)`. Positive distances are identified with
positive barycentric coordinates. In particular, this gives coefficients
`5/2` on tetrahedron edge interiors and `3` at its vertices.

For an arbitrary indexed `N`-point family at an actual geometric median,
put `R = Σᵢ |Vᵢ-P|` and let `E_m` sum distances to all closed faces with
`m` vertices. For every `N ≥ 3` and `2 ≤ m < N`, the converse now states

$$
E_m=\frac{\binom Nm}{N}\sqrt{\frac{N-m}{m(N-1)}}R
\quad\Longleftrightarrow\quad
\text{a regular simplex centered at }P,
\qquad R>0.
$$

The zero-radius alternative is exactly `Vᵢ=P` for every index. Equality at
one admissible face size forces equality at all admissible face sizes.
The [dimension corollaries](ShieldsKazarinoff/MedianEqualityDimension.lean)
derive affine independence and affine dimension `N-1`; the hierarchy is
strict for positive total radius when the ambient dimension is smaller.
The [higher-dimensional proof map](research/higher_dimensional_formalization.md)
explains the source statements and the equality argument at `m=N-1`.

## What changed in the unrestricted proof

- The planar deficit inequality now has a hand proof covering every coefficient and boundary case. A degree-ten polynomial is handled by explicit concavity and rational endpoint bounds.
- A minimum enclosing ball selects a base for a constructive supporting-plane proof. Four explicit unit-ball vectors certify every observation point in the tetrahedron simultaneously.
- A new facet stationary theorem makes the supporting-plane-to-closed-face transfer entirely analytic. The transfer works for every constant `0 < kappa <= 2sqrt(2)`.
- The result is strict for every nondegenerate tetrahedron and every point of it, including its boundary; the classical collapsing family proves the constant is optimal.

## Proof notes

- [Higher-dimensional formalization](research/higher_dimensional_formalization.md): arbitrary-cardinality angular induction, both Shields inequalities, interior sharpness, boundary strengthening, and converse median equality.
- [Shields formalization overview](research/shields_formalization.md): the common angular theorem, both Shields inequalities, explicit sharpness, and the precise generalization scope.
- [Complete unrestricted hand proof](research/unrestricted_hand_proof.md): self-contained proof of the sharp closed-face theorem, with all cases and equality arguments.
- [Supporting-plane construction](research/supporting_plane_hand_proof.md): minimum enclosing ball, explicit dual vectors, and strictness; uses the deficit lemma proved in the complete manuscript.
- [Facet stationary transfer](research/facet_stationary_transfer.md): analytic elimination of every partial side-face support at a facet maximum, plus an arbitrary-dimensional mixed-support identity.
- [Analytic core](research/analytic_core.md): spectral and exact weighted angular inequalities, sharp all-dimensional vertex–edge inequality, codimension-two versus facet inequality.
- [Geometric median hierarchy](research/geometric_median_hierarchy.md): sharp bounds for every face dimension at a geometric median, equality characterization, centroid and near-median refinements.
- [Edge–facet refinements](research/edge_facet_refinements.md): analytic 2.03 coefficient, height-dependent remainder, sharp boundary hierarchy, and reciprocal halfspace formulation.
- [Unrestricted 9/4 proof](research/edge_face_nine_quarters.md): Hlawka's inequality, explicit square-root estimates for four cut classes, and transfer to actual closed edges.
- [Uniform gap above 9/4](research/uniform_gap_above_nine_quarters.md): compactness upgrades the pointwise strict bound to an unspecified uniform improvement. The [complete source proof guide](research/strict_interval_lean_proof.md) explains the shorter boundary argument used in the uncompiled Lean draft.
- [Three-height scalar reduction](research/support_three_scalar_exclusion.md): exact contraction, the normalized radius exclusion, and a rational formulation of the remaining open inequality.
- [Reciprocal-cut theorem](research/reciprocal_cut_reduction.md) and [boundary proofs](research/reciprocal_cut_boundary.md): complete analytic `5/2` theorem under `R >= 10`, including all fifteen cuts and arbitrary heights. The same note supplies two additional explicit geometric regions.
- [Normal-boundary 5/2 proof](research/global_geometric_closure.md): coplanar enclosure and an enclosing triple with an arbitrary fourth normal. This normal-space boundary is different from the observation point lying on a tetrahedron face.
- [Remaining full-dimensional target](research/global_halfspace_closure.md) and [dual-certificate barriers](research/global_challenge.md): precise unresolved steps, without claiming an unrestricted sharp proof.
- [Sharp two-pair theorem](research/two_pair_five_halves.md) and [paired-weight symmetrization](research/paired_weight_five_halves.md): a complete analytic `5/2` proof under paired balancing coefficients, including arbitrary heights.
- [Exact certificate obstructions](research/certificate_counterexamples.md): the fixed-core proposal and the union of five simple witnesses can fail, with no counterexample to the geometric inequality asserted.
- [Edge-numerator closed-face transfer](research/generic_geometry.md): negative stress, endpoint Gram obstruction, penalized interior and facet stationary theorems, compactness, and equality of the closed-facet and supporting-plane optimal coefficients.
- [Vertex–facet edge theorem](research/edge_vertex_facet.md): sharp higher-dimensional edge inequality for closed facets, extending Clark's supporting-plane result with endpoint checks.
- [Closed-face transfer](research/closed_face_transfer.md): interior stationary elimination, analytic facet theorem, compactness, and the superseded verification ledger.
- [Historical attack note](research/archive/closed_face_unrestricted_attack.md): earlier partial reductions; retained as an archive, with current status superseding its progress descriptions.

## Research priorities

1. Obtain independent mathematical review of the unrestricted hand proof.
2. Review the Lean source draft and, in a separately authorized checking pass, resolve elaboration and kernel-checking issues.
3. Close the unrestricted `5/2` edge–face lower target in [PR #3's research track](research/optimal_edge_face_target.md); the upper obstruction and exact edge-domain optimum now have uncompiled Lean drafts.
4. Investigate higher-dimensional extensions of the explicit dual-vector construction.

## Attribution and limitations

The classical triangle ingredients, Kazarinoff's 1957 special cases and sharp limiting configuration, and Clark's 2026 sharp edge coefficient are not claimed as new. The analytic replacement for the unrestricted supporting-plane computation, the closed-face transfer, and the explicit dual construction are new to this investigation; historical priority remains provisional. Extending the Lean draft does not establish literature novelty. No Lean build, kernel verification, or external peer review has been performed.

- [Klee, Unsolved Problems in Intuitive Geometry, K18](https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=54)
- [N. D. Kazarinoff (1957), pp. 99–104](https://doi.org/10.1307/mmj/1028988999)
- [J. Clark (2026), version 3](https://doi.org/10.5281/zenodo.24635832)
- [Clark's verifier](https://github.com/215philadphia/kazarinoff-verify)

