# Lean formalization draft

**Status: uncompiled source draft.** No Lean compiler, Lake build, theorem
elaboration, tests, or CI have been run. The intended proofs use ordinary
Lean proof terms and tactics; no external interval certificate, numerical
oracle, or native evaluator is part of the argument. Source review does not
establish that Lean accepts these scripts.

## Source inventory

The delivered draft contains **74 Lean files and 15,729 source lines**.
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

Import `ShieldsKazarinoff`. The combined public declarations are in
[`ShieldsKazarinoff/Shields.lean`](ShieldsKazarinoff/Shields.lean); the sharp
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
| `shields_both`, `all_three_closed_inequalities` | Combined statements of the original problems |
| `Angular.tetra_energy_le`, `Angular.tetra_energy_lt` | Actual enclosing half-angle kernel inequality, including zero weights |
| `Median.geometricMedian_faceDistanceSum_le` | All indexed face sizes at an actual geometric median, in any finite-dimensional real inner-product space |
| `Median.regular_hierarchy_equality`, `Median.hierarchyCoefficient_optimal` | Regular-simplex attainment and optimality, with an explicit coordinate model |
| `median_tetrahedral_bounds` | At a geometric median, `D1 ≤ (sqrt(3)/2) D0` and `D2 ≤ D0/3` |
| `Centroid.centroid_edges_variance` | Exact radius-variance strengthening of the centroid edge bound |
| `Centroid.centroid_facetDistanceSum_le` | The facet bound at a centroid, for arbitrary indexed families |
| `Centroid.barycentric_facetDistanceSum_le` | A quantitative facet certificate from actual barycentric coordinates |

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
| `MedianBalance`, `MedianFaces`, `MedianSampling`, `MedianHierarchy` | Genuine minimizers and unit-ball subgradients, reciprocal-radius face witnesses, exact finite sampling identities, and the hierarchy |
| `MedianRegular`, `MedianSharpness` | Exact closed-face distances for a regular Gram configuration, explicit standard simplex, and a regular tetrahedron in three dimensions |
| `CentroidFacets`, `CentroidEdges`, `Shields` | Barycentric certificates, centroid variance, and the final common entry point |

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

The all-dimensional unrestricted angular/vertex–edge/codimension-two
inequalities, the exact weighted angular maximum, the converse equality
classification for the median hierarchy, the sharp boundary hierarchy, and
the higher-dimensional edge-observation vertex–facet theorem remain research
notes. They are not asserted as completed Lean drafts by this delivery.

Compilation may reveal syntax, elaboration, API, or tactic failures, and
independent mathematical review may identify substantive errors. A future
kernel-checking pass is a separate task. The present delivery must not be
described as a verified proof or a completed Palomar submission.
