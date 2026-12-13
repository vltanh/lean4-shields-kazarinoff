# Formalization scope and proof map

## Scope and entry point

Import `ShieldsKazarinoff`. The combined tetrahedral declarations are in
[`ShieldsKazarinoff/Shields.lean`](../ShieldsKazarinoff/Shields.lean), and the
higher-dimensional declarations are in
[`ShieldsKazarinoff/ShieldsGeneral.lean`](../ShieldsKazarinoff/ShieldsGeneral.lean). The sharp
vertex-to-face declarations are in
[`ShieldsKazarinoff/Main.lean`](../ShieldsKazarinoff/Main.lean).

With `D0` the sum of four vertex distances, `D1` the sum of six closed-edge
distances, and `D2` the sum of four closed-triangular-face distances, the
combined statement is:

```lean
theorem all_three_closed_inequalities (V : Config) (hV : Nondegenerate V)
    (P : E3) (hP : P ∈ carrier V) :
    (2 * Real.sqrt 2) * D2 V P < D0 V P ∧
      D1 V P < D0 V P ∧ 2 * D2 V P < D1 V P
```

The sharp vertex-to-face statement is the unrestricted **strict** inequality:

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

| Declaration | Conclusion |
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
| `shields_both`, `all_three_closed_inequalities` | Combined statements of the original problems |
| `Angular.tetra_energy_le`, `Angular.tetra_energy_lt` | Actual enclosing half-angle kernel inequality, including zero weights |
| `Median.geometricMedian_faceDistanceSum_le` | All indexed face sizes at an actual geometric median, in any finite-dimensional real inner-product space |
| `Median.regular_hierarchy_equality`, `Median.hierarchyCoefficient_optimal` | Regular-simplex attainment and optimality, with an explicit coordinate model |
| `median_tetrahedral_bounds` | At a geometric median, `D1 ≤ (sqrt(3)/2) D0` and `D2 ≤ D0/3` |
| `Centroid.centroid_edges_variance` | Exact radius-variance strengthening of the centroid edge bound |
| `Centroid.centroid_facetDistanceSum_le` | The facet bound at a centroid, for arbitrary indexed families |
| `Centroid.barycentric_facetDistanceSum_le` | A quantitative facet certificate from actual barycentric coordinates |
| `Angular.general_energy_le`, `Angular.general_energy_lt` | Enclosing angular inequality for every `N ≥ 2`, strict for `N ≥ 4`, distinct directions, and nonnegative nonzero weights |
| `Angular.general_energy_le_real`, `Angular.general_energy_lt_real` | The corresponding quadratic-form bounds for arbitrary real weights |
| `shields_vertex_edge_general`, `shields_weighted_vertex_edge_general` | Strict unweighted and weak signed-weight vertex-to-edge bounds for arbitrary enclosing `N ≥ 4` indexed points |
| `shields_simplex_vertex_edge`, `shields_vertex_edge_sharpness_general`, `vertex_edge_bound_general_iff` | Optimal coefficient `(n-1)/2` for `n`-simplices, with explicit sharpness in `ℝ^n` at strictly interior points |
| `shields_codimension_two_strict`, `shields_codimension_two_euclidean` | Strict coefficient `(n+1)/2` between closed codimension-two faces and closed facets, for every `n ≥ 3` |
| `shields_codimension_two_boundary_strict`, `shields_codimension_two_stratified` | Stronger bound from the number of positive barycentric coordinates, combined with the universal coefficient |
| `shields_simplex_both` | Both higher-dimensional Shields inequalities together |
| `Median.geometricMedian_equality_iff_regular` | For positive total radius, equality at any admissible median level iff the centered Gram matrix is regular |
| `Median.geometricMedian_equality_iff_coincident_or_regular` | Full classification including the all-coincident zero-radius case |
| `Median.geometricMedian_equality_all_levels` | Equality at one admissible face size forces equality at every admissible size |
| `Median.geometricMedian_equality_affineIndependent`, `Median.geometricMedian_equality_affineDimension` | Equality with positive total radius forces affine independence and affine dimension `N-1` |
| `Median.geometricMedian_equality_dimension_bound`, `Median.geometricMedian_faceDistanceSum_lt_of_dimension` | Equality requires ambient dimension at least `N-1`, below that dimension every positive-radius case is strict |

## Optimal tetrahedral edge-to-facet coefficient

Let $\kappa$ be the supremum of the real coefficients $c$ such that
$cD_2(P) \le D_1(P)$ for every nondegenerate tetrahedron and every point
in its closed hull. The coefficient $\kappa$ is admissible and satisfies
$9/4 < \kappa \le 5/2$. The exact unrestricted value is open.

| Declaration | Conclusion |
|---|---|
| [`shields_edge_face_nine_quarters`](../ShieldsKazarinoff/ShieldsFacetNineQuarters.lean) | The explicit coefficient `9/4` works on the closed hull. |
| [`shields_edge_face_exists_strict_uniform_gap`](../ShieldsKazarinoff/OptimalEdgeFaceStrict.lean) | A common positive gap above `9/4` gives a strict inequality on the closed hull. |
| [`OptimalEdgeFace.optimalCoefficient_strict_interval`](../ShieldsKazarinoff/OptimalEdgeFaceStrict.lean) | The optimal universal coefficient lies in `(9/4, 5/2]`. |
| [`edge_face_interior_upper_obstruction`](../ShieldsKazarinoff/OptimalEdgeFaceSharpness.lean) | Explicit strictly interior configurations rule out each coefficient above `5/2`. |
| [`edge_supported_bound_iff`](../ShieldsKazarinoff/OptimalEdgeFaceSharpnessBoundary.lean) | Restricted to edges and vertices, a coefficient works exactly when it is at most `5/2`. |
| [`shields_edge_face_five_halves_angle_region`](../ShieldsKazarinoff/FiveHalvesAngleCertificates.lean) | Rational allocations certify `5/2` under explicit conditions on the facet normals. |
| [`shields_edge_face_five_halves_near_antipodal`](../ShieldsKazarinoff/NearAntipodalFiveHalves.lean) | A pair of facet normals with inner product at most `-23/25` suffices for `5/2`. |

Balancing weights and Cauchy–Schwarz give lower bounds on the distances to
pairs of facets. The cut estimate controls their sum. Strictness on the
compact space of normalized feasible data gives a uniform improvement.
The edge-supported result uses the barycentric-support estimate, and the
sharpness examples use a collapsing family. [Cut estimate](research/edge_face_nine_quarters.md) ·
[Compactness proof](research/strict_interval_lean_proof.md) ·
[Interior and boundary examples](research/optimal_edge_face_sharpness.md) ·
[Angle certificates](research/five_halves_angle_certificates.md)

## Proof organization

| Modules | Mathematical content |
|---|---|
| `Common`, `CommonGeometry` | Actual hulls and distances, barycentric coordinates, continuity through degenerate configurations, compact normalization, scaling |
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
| `ShieldsVertexEdge`, `ShieldsVertexSharpness` | Both arbitrary-weight and strict unweighted vertex-to-edge inequalities, explicit interior sharpness |
| `ShieldsFacetIndexing`, `HalfspaceBounds`, `ShieldsFacetGeometry`, `ShieldsFacetBounds` | Complementary faces, actual closest-point normals, zero-height normals, ray-exit enclosure, two-halfspace bounds, the edge-to-face theorem |
| `ShieldsFacetHeight`, `ShieldsFacetRefinement` | Two elementary square-root chord bounds, normalized height spread, an obtuse-normal estimate, and the uniform `2.03` improvement |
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

The geometric structures store incidences, lengths, barycentric data, and
first-variation equations. These enter the proofs of the deficit bound, apex
margin, full projection support, and closed-face inequality.

## Proof details

The two-upper deficit case uses geometric-mean normalization directly.
The weighted first variation gives
`t^2 - 2*t + sqrt(2)/2 > 0`; the box parameter gives
`t + 1/t < 71/28`. Rational comparisons force `3/2 < t < 21/10`.

The closed-face envelope derivative is proved by transporting the minimizing
coefficients at a perturbed configuration back to the original face. If the
vertex perturbation has norm `δ` and the original foot has norm `h`, the
transported point `Y` satisfies `‖Y-X‖² ≤ 4hδ + 4δ²`. Affine coordinates then
give continuity of the coefficients. Two direct minimizer comparisons bound
the squared-distance remainder by a factor tending to zero times `δ`.
The ordinary square-root derivative gives the derivative of the distance. Vanishing
barycentric coefficients and degenerate perturbed configurations are allowed.

The `2.03` edge-to-face improvement uses only the basic angular spectral bound.
After normalization, weighted Cauchy–Schwarz controls the sum of square roots
of the face heights. Two square-root chord estimates force the least height
below `1/75`; a three-normal core and an explicit obtuse-normal dual vector
finish the contradiction. Each endpoint comparison is a rational square comparison.

The all-cardinality angular proof deletes just one index at a boundary
maximum, so its induction uses a single column estimate and one scalar
square. The Hessian trace is taken in the actual linear span; no extra
isometric embedding is assumed. The median converse uses actual nearest
centroids as well as constant subset-sum norms, which is necessary at the
endpoint face size `m=N-1`. See the
[higher-dimensional proof map](research/higher_dimensional_formalization.md).

## Toolchain

- Lean and Mathlib use the `v4.37.0-rc2` release.
- The [Lake manifest](../lake-manifest.json) pins the exact dependency commits.

## Research claims outside the Lean development

The [fixed-weight angular maximum](proofs/shields-angular.md), the [sharp
boundary hierarchy](proofs/edge-facet.md), and the [higher-dimensional
vertex-to-closed-facet bound for edge points](research/edge_vertex_facet.md)
are mathematical research notes. The sharp universal codimension-two
coefficient is open in the research program. The explicit regular median
model uses `ℝ^N` and has affine dimension `N-1`. The vertex-to-edge
sharpness construction for an `n`-simplex uses `ℝ^n`.

See [prior work](prior-work.md) for attribution and
comparisons with the literature.
