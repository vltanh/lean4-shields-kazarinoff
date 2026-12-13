# Lean formalization draft

**Status: uncompiled source draft.** No Lean compiler, Lake build, theorem
elaboration, tests, or CI have been run. The intended proofs use ordinary
Lean proof terms and tactics; no external interval certificate, numerical
oracle, or native evaluator is part of the argument. Source review does not
establish that Lean accepts these scripts.

## Source inventory

The delivered draft contains **110 Lean files and 23,833 source lines**.
The delivered draft contains explicit proof scripts for all three original
tetrahedral inequalities, their boundary cases, and the additional results
listed below. Every formerly isolated proof obligation in those statements
has an explicit proof script.
A lexical source audit, excluding comments and string literals, found no
`sorry`, `admit`, declared `axiom`, `opaque`, `unsafe`, `native_decide`, or
direct `sorryAx` use. All local imports exist and the local import graph is
acyclic. A declaration-name and delimiter scan found no structural conflict.

These are source-inspection results. No Lean parser, elaborator, tactic, or
kernel was executed, so this inventory does not certify successful checking.

## Scope and entry point

Import `ShieldsKazarinoff`. The combined tetrahedral declarations are in
[`ShieldsKazarinoff/Shields.lean`](ShieldsKazarinoff/Shields.lean), and the
higher-dimensional declarations are in
[`ShieldsKazarinoff/ShieldsGeneral.lean`](ShieldsKazarinoff/ShieldsGeneral.lean); the sharp
vertex–face declarations remain in
[`ShieldsKazarinoff/Main.lean`](ShieldsKazarinoff/Main.lean).

With `D0` the sum of four vertex distances, `D1` the sum of six closed-edge
distances, and `D2` the sum of four closed-triangular-face distances, the
combined statement is:

```lean
theorem all_three_closed_inequalities (V : Config) (hV : Nondegenerate V)
    (P : E3) (hP : P ∈ carrier V) :
    (2 * Real.sqrt 2) * D2 V P < D0 V P ∧
      D1 V P < D0 V P ∧ 2 * D2 V P < D1 V P
```

The sharp vertex–face statement is the unrestricted **strict** inequality:

```lean
theorem kazarinoff_closed_faces (V : Config) (hV : Nondegenerate V)
    (P : E3) (hP : P ∈ carrier V) :
    (2 * Real.sqrt 2) * (∑ i, Metric.infDist P (closedFace V i)) <
      ∑ i, dist P (V i)
```

Here `E3` is `EuclideanSpace ℝ (Fin 3)`, `Config` is `Fin 4 → E3`,
`Nondegenerate V` means `AffineIndependent ℝ V`, and `carrier V` is the
convex hull of the four vertices. `closedFace V i` is the convex hull of
the other three vertices. Thus the statement includes boundary observation
points and uses actual closed triangular faces.

Additional public results:

| Declaration | Intended conclusion |
|---|---|
| `supporting_plane_strict` | Strict supporting-plane inequality on the whole closed tetrahedron |
| `closed_bound_iff` | A real coefficient works universally exactly when it is at most `2 * Real.sqrt 2` |
| `strict_closed_bound_iff` | The same characterization for the strict inequality |
| `interior_closed_bound_iff` | The constant is still optimal when the observation point must be strictly interior |
| `optimal_closed_constant` | `2 * Real.sqrt 2` is the greatest admissible coefficient |
| `optimal_interior_constant` | The same greatest-coefficient statement on the interior domain |
| `closed_bound_iff_plane_bound` | Universal closed-face and supporting-plane bounds are equivalent for every `0 < c ≤ 2 * Real.sqrt 2` |
| `strict_closed_bound_iff_strict_plane_bound` | The corresponding strict transfer equivalence |
| `shields_vertex_edge` | `D1 < D0`, including every boundary point |
| `shields_weighted_vertex_edge` | Arbitrary real vertex weights: the weighted edge sum is at most the sum of squared weights times vertex radii |
| `shields_vertex_edge_sharpness` | Every coefficient below one fails on an explicit strictly interior family |
| `vertex_edge_bound_iff` | A universal upper coefficient for `D1 / D0` works exactly when it is at least one |
| `shields_edge_face_strict` | `2 D2 < D1` for the actual closed edges and faces |
| `shields_edge_face_203`, `all_three_strengthened` | Uniform strict improvement to `2.03 D2 < D1`, with all three inequalities in one statement |
| `shields_edge_face_nine_quarters` | New unrestricted bound `(9/4) D2 ≤ D1` for actual closed edges and facets, including boundary observation points |
| `shields_both`, `all_three_closed_inequalities` | Combined statements of the original problems |
| `Angular.tetra_energy_le`, `Angular.tetra_energy_lt` | Actual enclosing half-angle kernel inequality, including zero weights |
| `Median.geometricMedian_faceDistanceSum_le` | All indexed face sizes at an actual geometric median, in any finite-dimensional real inner-product space |
| `Median.regular_hierarchy_equality`, `Median.hierarchyCoefficient_optimal` | Regular-simplex attainment and optimality, with an explicit coordinate model |
| `median_tetrahedral_bounds` | At a geometric median, `D1 ≤ (sqrt(3)/2) D0` and `D2 ≤ D0/3` |
| `Centroid.centroid_edges_variance` | Exact radius-variance strengthening of the centroid edge bound |
| `Centroid.centroid_facetDistanceSum_le` | The facet bound at a centroid, for arbitrary indexed families |
| `Centroid.barycentric_facetDistanceSum_le` | A quantitative facet certificate from actual barycentric coordinates |
| `Angular.general_energy_le`, `Angular.general_energy_lt` | Enclosing angular inequality for every `N ≥ 2`; strict for `N ≥ 4`, distinct directions, and nonnegative nonzero weights |
| `Angular.general_energy_le_real`, `Angular.general_energy_lt_real` | The corresponding quadratic-form bounds for arbitrary real weights |
| `shields_vertex_edge_general`, `shields_weighted_vertex_edge_general` | Strict unweighted and weak signed-weight vertex–edge bounds for arbitrary enclosing `N ≥ 4` indexed points |
| `shields_simplex_vertex_edge`, `shields_vertex_edge_sharpness_general`, `vertex_edge_bound_general_iff` | Optimal coefficient `(n-1)/2` for `n`-simplices, with explicit sharpness in `ℝ^n` at strictly interior points |
| `shields_codimension_two_strict`, `shields_codimension_two_euclidean` | Strict coefficient `(n+1)/2` between closed codimension-two faces and closed facets, for every `n ≥ 3` |
| `shields_codimension_two_boundary_strict`, `shields_codimension_two_stratified` | Stronger bound from the number of positive barycentric coordinates, combined with the universal coefficient |
| `shields_simplex_both` | Both higher-dimensional Shields inequalities together |
| `Median.geometricMedian_equality_iff_regular` | For positive total radius, equality at any admissible median level iff the centered Gram matrix is regular |
| `Median.geometricMedian_equality_iff_coincident_or_regular` | Full classification including the all-coincident zero-radius case |
| `Median.geometricMedian_equality_all_levels` | Equality at one admissible face size forces equality at every admissible size |
| `Median.geometricMedian_equality_affineIndependent`, `Median.geometricMedian_equality_affineDimension` | Equality with positive total radius forces affine independence and affine dimension `N-1` |
| `Median.geometricMedian_equality_dimension_bound`, `Median.geometricMedian_faceDistanceSum_lt_of_dimension` | Equality requires ambient dimension at least `N-1`; below that dimension every positive-radius case is strict |
| `edge_face_interior_upper_obstruction`, `edge_face_universal_coefficient_le_five_halves` | Explicit interior tetrahedra rule out every universal edge–face coefficient above `5/2` |
| `edge_supported_bound_iff` | On the edge/vertex observation domain, a coefficient works exactly when it is at most `5/2` |
| `OptimalEdgeFace.universalBound_iff_interiorBound` | The weak universal coefficient is unchanged by excluding boundary points |
| `OptimalEdgeFace.optimalCoefficient_interval` | The actual optimal universal coefficient lies in `[9/4,5/2]` |
| `OptimalEdgeFace.optimalCoefficient_strict_interval` | The stronger strict interval `9/4 < κ ≤ 5/2`, with compactness and all geometric premises discharged |
| `OptimalEdgeFace.exists_uniform_coefficient_gt_nine_quarters`, `exists_positive_uniform_gap` | One coefficient strictly above `9/4` works for every tetrahedron and every point of its closed hull |
| `shields_edge_face_strict_nine_quarters`, `shields_edge_face_exists_strict_uniform_gap` | Strict individual and uniformly strengthened actual closed-edge/closed-facet inequalities |
| `OptimalEdgeFace.optimalCoefficient_admissible` | The supremum of all valid coefficients is itself valid; this does not assert geometric equality attainment |
| `Hlawka.hlawka`, `Hlawka.balanced_unit_pair_norm_sum_le_one` | Classical algebraic norm inequality and its normalized balanced-four-vector instance |
| `NineQuarters.ordered_weighted_bound` | Four scalar cut classes imply the lower bound for arbitrary ordered nonnegative heights |
| `EnclosingTrianglePolynomial.ordered_triangle_certificate` | Explicit polynomial part of the normal-enclosure-boundary `5/2` proof; no geometric `5/2` theorem is asserted by this declaration |
| `edge_face_barycentric_bounds`, `gram_obstruction_scalar_endpoint` | Endpoint displacement bounds and the scalar Gram obstruction used in the new edge-numerator transfer; the full transfer is not asserted in Lean |
| `shields_edge_face_five_halves_near_antipodal` | Actual closed-edge/closed-facet coefficient `5/2` when a pair of translated nearest-facet unit normals has inner product at most `-23/25` |
| `shields_edge_face_five_halves_angle_region` | Actual closed-edge/closed-facet coefficient `5/2` under any of six explicit rational angle criteria, with every allocation constructed from the stated geometric hypotheses |
| `SupportThreeScalarAlgebra.baseline_contract`, `transverse_triangle_contract` | The maximum-sum baseline and transverse triangle inequalities survive a common positive radius contraction |
| `SupportThreeScalarAlgebra.sqrtLower7_le`, `inverseCube_le_upper23` | Exact rational bounds for a square root and its reciprocal cube, with printed polynomial identities |
| `SupportThreeScalarAlgebra.comparison_quadratic_consequence` | A weighted-Cauchy consequence of the positive-denominator comparison condition; it does not prove the remaining compact positivity assertion |
| `ReciprocalCutAlgebra.reciprocal_sos_bound`, `boundary_polynomial_ge_twenty` | The sum-of-squares estimate and explicit positive polynomial component of the final reciprocal-cut boundary case |

These are draft declarations, not claims of kernel verification.

## Proof organization

| Modules | Work performed |
|---|---|
| `Common`, `CommonGeometry` | Actual hulls and distances; barycentric coordinates; continuity through degenerate configurations; compact normalization; scaling |
| `DeficitData`, `DeficitGram`, `DeficitLift` | Geometric deficit data, exact Gram identities, and norm lifting with the equality conditions |
| `DeficitScalar`, `DeficitCritical`, `DeficitPolynomial`, `DeficitPair` | Rational bounds, polynomial sign arguments, critical-point estimates, and the pair-vertex comparison |
| `DeficitOptimization`, `DeficitSymmetry` | Compact box maxima, elementary first and second variations, and coefficient permutation identities |
| `DeficitExceptional`, `DeficitInterior`, `DeficitLower`, `DeficitOneUpper`, `DeficitTwoUpper` | Every coefficient regime and every box boundary pattern |
| `DeficitFaces`, `DeficitBox`, `Deficit` | Assembly of the unrestricted deficit norm bound and its equality implication |
| `PlanesCoordinates`, `PlanesDual`, `PlanesFrame`, `PlanesRadial` | Actual oriented supporting planes, affine dual certificates, and the base circumcircle and normal frame |
| `PlanesBall`, `PlanesTwoSupport`, `PlanesSelection`, `PlanesSphere` | Minimum enclosing ball and its two-, three-, and four-point support branches |
| `PlanesAlgebra`, `PlanesCircle`, `PlanesCone`, `PlanesRepair`, `Planes` | Scalar comparisons, planar cone reduction, deficit repair, and the strict supporting-plane theorem |
| `TransferProjection` | Existence and uniqueness of nearest points, complementarity, coefficient continuity, and the closed-face distance derivative |
| `TransferTriangle`, `TransferBoundary`, `TransferStrata`, `TransferCoplanar` | Weighted triangle inequality, edge bounds, barycentric strata, the Gram obstruction, and degenerate configurations |
| `TransferCentroid`, `TransferStationary` | Strict ratio bound and first variations at interior and facet maxima |
| `TransferSupportCore`, `TransferGramSupport`, `TransferSupport` | Projection support counts, stress identities, finite support classification, and elimination of partial supports |
| `Transfer` | Compactness argument, strictness, and transfer for every admissible positive coefficient |
| `Sharpness`, `Main` | Explicit interior sharpness family and final public statements |
| `FiniteGeometry`, `FinitePairs`, `SegmentBounds` | Indexed closed hulls, unordered-pair counting, translation, endpoint/midpoint/bisector witnesses, zero-radius cases |
| `AngularBasic`, `AngularBoundary` | Enclosing unit vectors, column bounds, weighted triangle identity, and the boundary block estimate |
| `AngularJet`, `AngularFeasible`, `AngularVariation`, `Angular` | Ordinary derivative rules, explicit feasible perturbations, summed second derivative, compact maximum, and the spectral bound |
| `AngularStrict` | Strictness when some weights vanish, by a three-variable square completion |
| `ShieldsVertexEdge`, `ShieldsVertexSharpness` | Both arbitrary-weight and strict unweighted vertex–edge inequalities; explicit interior sharpness |
| `ShieldsFacetIndexing`, `HalfspaceBounds`, `ShieldsFacetGeometry`, `ShieldsFacetBounds` | Complementary faces; actual closest-point normals; zero-height normals; ray-exit enclosure; two-halfspace bounds; the edge–face theorem |
| `ShieldsFacetHeight`, `ShieldsFacetRefinement` | Two elementary square-root chord bounds, normalized height spread, an obtuse-normal estimate, and the uniform `2.03` improvement |
| `Hlawka`, `NineQuartersCuts` | Algebraic Hlawka identity, four explicit scalar cut inequalities, and nested height decomposition |
| `NineQuartersGeometry`, `ShieldsFacetNineQuarters` | Genuine pair dual vectors, positive denominators, sorting, and the unrestricted actual closed-edge bound with coefficient `9/4` |
| `NineQuartersStrictCuts` | Explicit denominator enlargement, strict scalar cuts, strict geometric triangle caps, and height sorting |
| `NineQuartersZeroWeight`, `NineQuartersPointwise` | Zero-weight core triple and equality exclusion; repeated/antipodal reweighting; strict pointwise theorem with no rank restriction |
| `NineQuartersCompact`, `OptimalEdgeFaceStrict` | Closed compact normalized data, continuous objective, uniform positive gap, actual closed-edge transfer, and the unconditional strict optimal-value interval |
| `EnclosingTrianglePolynomial` | Printed positive polynomial expansions for the enclosing-triangle determinant certificate; the matrix and geometric assembly remain a hand proof |
| `EdgeFaceTransferAlgebra` | Two exact scalar components of the endpoint-valid Gram obstruction; no compactness or geometric transfer assembly is claimed |
| `MedianBalance`, `MedianFaces`, `MedianSampling`, `MedianHierarchy` | Genuine minimizers and unit-ball subgradients, reciprocal-radius face witnesses, exact finite sampling identities, and the hierarchy |
| `MedianRegular`, `MedianSharpness` | Exact closed-face distances for a regular Gram configuration, explicit standard simplex, and a regular tetrahedron in three dimensions |
| `CentroidFacets`, `CentroidEdges`, `Shields` | Barycentric certificates, centroid variance, and the final common entry point |
| `FinitePairsGeneral` | Pair-sum algebra, restriction to finite subsets, and deletion of a zero row |
| `AngularGeneralFinite`, `AngularGeneralBoundary`, `AngularGeneralVariation`, `AngularGeneral` | Compactness, deletion of one barycentric index, variation in the actual span, cardinality induction, and strictness |
| `ShieldsVertexGeneral`, `ShieldsVertexGeneralSharpness` | Arbitrary-cardinality closed-edge bounds, zero-radius cases, and an interior sharpness family in `ℝ^n` |
| `SimplexGeneralCoordinates`, `SimplexGeneralProjection`, `SimplexGeneralGeometry` | Actual affine bases, compact-facet projections, zero-height normals, enclosure, and distinctness in every finite dimension |
| `ShieldsFacetGeneral`, `ShieldsFacetGeneralBoundary` | Closed ridges, strict facet comparison, positive barycentric support, and vertex strictness |
| `MedianEqualityFinite`, `MedianEqualitySaturation`, `MedianEqualityFaces`, `MedianEquality` | Finite equality cases, exclusion of zero radii, equal radii, closest centroids, and converse Gram classification |
| `MedianEqualityDimension` | Affine independence, exact affine dimension, ambient dimension obstruction, and strictness below dimension `N-1` |
| `ShieldsGeneral` | Combined higher-dimensional statements and simplex median equality wrapper |
| `OptimalEdgeFaceSharpness`, `OptimalEdgeFaceSharpnessBoundary` | Explicit interior and edge-domain upper obstructions, positive barycentric support, and exact edge-domain optimality |
| `OptimalEdgeFace` | Definition and bracket of the genuine unrestricted optimum, density reduction, and clearly labeled open target propositions |
| `NearAntipodalFiveHalves` | Six explicit pair allocations and the actual closed-edge/closed-facet geometric theorem in the stated normal-angle region |
| `FiveHalvesAngleCertificates` | Six rational allocation matrices, norm and row-sum proofs, and their complete closed-edge/closed-facet application after permutation and translation |
| `SupportThreeScalarAlgebra` | Rational radical bounds, maximum-sum monotonicity, scalar contraction, rational relaxation, and the weak quadratic comparison consequence |
| `ReciprocalCutAlgebra` | Exact sum-of-squares identity, coefficient decomposition, and `P >= 20` on the final compact boundary domain |

The geometric structures store incidences, lengths, barycentric data, or
first-variation equations. The deficit inequality, good apex margin, full
projection support, and final closed-face inequality are proved downstream;
they are not inserted as fields of the original geometric input.

## Useful simplifications in this draft

The two-upper deficit case uses geometric-mean normalization directly.
The weighted first variation gives
`t^2 - 2*t + sqrt(2)/2 > 0`; the box parameter gives
`t + 1/t < 71/28`. Rational comparisons force `3/2 < t < 21/10`.
This replaces a longer ordering argument for the three relation coefficients.

The closed-face envelope derivative is proved by transporting the minimizing
coefficients at a perturbed configuration back to the original face. If the
vertex perturbation has norm `δ` and the original foot has norm `h`, the
transported point `Y` satisfies `‖Y-X‖² ≤ 4hδ + 4δ²`. Affine coordinates then
give continuity of the coefficients. Two direct minimizer comparisons bound
the squared-distance remainder by a factor tending to zero times `δ`;
the ordinary square-root derivative finishes the argument. Vanishing
barycentric coefficients and degenerate perturbed configurations are allowed.

The `2.03` edge–face improvement uses only the basic angular spectral bound.
After normalization, weighted Cauchy–Schwarz controls the sum of square roots
of the face heights. Two square-root chord estimates force the least height
below `1/75`; a three-normal core and an explicit obtuse-normal dual vector
finish the contradiction. This avoids both the exact weighted angular
maximum and a finite enumeration of the height polytope. Every endpoint
comparison is an exact rational square comparison printed in the source.

The new `9/4` proof uses two Cauchy–Schwarz certificates for each pair of
normals. Hlawka's identity bounds the sum of the three opposite-pair norm
denominators by one. Four elementary cut inequalities then control all
fifteen nonempty subsets of the four heights. Sorting the heights gives an
exact positive combination of four nested cuts. The geometric module
derives every scalar hypothesis from actual nearest-facet normals and
transfers the pair certificates to the actual closed-edge distances.
The public theorem assumes only a nondegenerate tetrahedron and an
observation point in its closed convex hull.

The separate normal-enclosure-boundary `5/2` hand proof is in
[`research/global_geometric_closure.md`](research/global_geometric_closure.md).
Its explicit degree-eighteen determinant certificate is drafted in Lean;
the matrix positivity, star inequalities, and geometric transfer are not
yet assembled there. This boundary concerns the enclosing normal
configuration, not the location of the observation point on the tetrahedron.

The all-cardinality angular proof deletes just one index at a boundary
maximum, so its induction uses a single column estimate and one scalar
square. The Hessian trace is taken in the actual linear span; no extra
isometric embedding is assumed. The median converse uses actual nearest
centroids as well as constant subset-sum norms, which is necessary at the
endpoint face size `m=N-1`. See the
[higher-dimensional proof map](research/higher_dimensional_formalization.md).

## Pinned source versions

- Lean: `leanprover/lean4:v4.37.0-rc2`.
- Mathlib: [`52aa05ef6593d24ba15f7b297b0d20ca83bafcc4`](https://github.com/leanprover-community/mathlib4/tree/52aa05ef6593d24ba15f7b297b0d20ca83bafcc4).
- Project files: [`lakefile.toml`](lakefile.toml), [`lean-toolchain`](lean-toolchain).

The toolchain matches the pinned Mathlib source. That source was consulted
for API names and statements; the Lean programs were not executed.

## Limits of the present delivery

This draft covers all three original tetrahedral inequalities, the two
sharpness results just listed, supporting-plane transfer, and the stated
median/centroid generalizations. In particular, the geometric-median
hypothesis is the actual global minimizing property; its balancing
certificate is derived in the source, including when the median coincides
with a vertex. The closed-facet normal enclosure is likewise derived from
the actual nearest points and affine coordinates.

The unrestricted all-dimensional angular and vertex–edge inequalities,
the closed codimension-two versus facet inequality, the boundary lower
hierarchy, and the converse median equality classification now have source
proofs. The vertex–edge sharpness family lives in the actual dimension `n`.

The exact weighted angular maximum, the general-dimensional boundary
sharpness constructions, and higher-dimensional edge-observation
vertex–facet theorem remain research notes. The tetrahedral edge-domain
sharpness now has explicit uncompiled source. The optimal unrestricted
edge–face coefficient is still unresolved: the new source proves the
strict bracket `(2.25,2.5]` and the upper obstruction even for interior points.
`FiveHalvesTarget` and `StrictFiveHalvesTarget` are definitions of open
propositions, not asserted proofs. The full-dimensional positive-normal-basis
case at `5/2` remains unresolved. The 2026-12-13 two-pair theorem and
paired-weight symmetrization are hand proofs in `research/two_pair_five_halves.md`
and `research/paired_weight_five_halves.md`; no additional Lean formalization is
claimed for them. The fixed-core proposal in `research/global_challenge.md`
is now refuted by the exact examples in `research/certificate_counterexamples.md`.
The subsequent global transfer in `research/generic_geometry.md` proves
that the actual-edge/closed-facet and actual-edge/supporting-plane optimal
coefficients agree. Its penalized compactness and stationary geometry are
complete analytic arguments; only the endpoint Gram algebra has been
drafted in `EdgeFaceTransferAlgebra.lean`. The supporting-plane `5/2`
inequality remains open, so this transfer does not close the sharp target.
The strict bracket `9/4 < kappa <= 5/2` now has a complete uncompiled
source proof in `OptimalEdgeFaceStrict.lean`. Its compactness argument
stores bounded actual feasible pair vectors. The pointwise theorem uses a
short zero-weight argument and explicit reweighting, so the full
normal-boundary `5/2` theorem is not a dependency. The public theorem
discharges the internal `PointwiseStrict` premise with
`NineQuarters.pairSum_gt_nine_quarters`; no unproved final inequality is
assumed. The gap has no specified numerical size. The older
`optimalCoefficient_interval` retains its weak bracket for compatibility.
See `research/strict_interval_lean_proof.md` for the complete proof map.

The three-positive-height note proves a common-radius normalization and
an exclusion of normalized radii at least `5/3`. Only its scalar contraction,
radical estimates, and comparison algebra are drafted in the new source;
the remaining compact positivity assertion is open. The reciprocal-cut
notes now give a complete analytic `5/2` theorem for the region `R >= 10`,
including every minimizing stratum and all fifteen cuts. This conditional
geometric theorem is **not** claimed formalized. The unrestricted problem
still includes `R < 10` and remains open.

The new angle-region theorem has a complete uncompiled geometric source
draft. Its generic allocation structure is populated by explicit rational
matrices; the public conclusion assumes one of the listed normal-angle
conditions, not an unproved allocation or the desired distance inequality.
The sharp tied-minimum reciprocal theorem, the minimum-pendant and
tree-graph theorems, the contracted-height bound
`max h/min h < 15-2sqrt(34)`, and the independent-variation matrix and
regular cubic remain hand proofs in their respective research notes.
The all-obtuse boundary-descent note records additional proved reductions
and the still-open direct-cap and hub-pendant cases.
None is represented as a completed Lean proof of the unrestricted target.

The explicit general median attainment model remains in
`ℝ^N`; a separate isometric realization in `ℝ^(N-1)` is not supplied.

Compilation may reveal syntax, elaboration, API, or tactic failures, and
independent mathematical review may identify substantive errors. A future
kernel-checking pass is a separate task. The present delivery must not be
described as a verified proof or a completed Palomar submission.
