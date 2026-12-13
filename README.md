# Shields–Kazarinoff geometry

Research drafts for the distance inequalities in Klee's problem K18 and their generalizations to simplices and finite point sets. All face distances in our geometric statements are distances to **closed faces**, not just their supporting planes.

## Status (2026-12-12)

| Problem | Current status |
|---|---|
| K18(ii), Shields: vertex–edge | Complete analytic and uncompiled Lean drafts of `D1 < D0`, including boundary points, arbitrary real vertex weights, and optimality of the coefficient `1`. |
| K18(iii), Shields–Kazarinoff: edge–face | Complete analytic and uncompiled Lean drafts of `2 D2 < D1`, strengthened to `2.03 D2 < D1`, including boundary points. Optimality of `2.03` is not claimed. |
| K18(i), Kazarinoff: vertex–face | Complete analytic proof draft of the sharp inequality `D0 > 2sqrt(2) D2`, for every point of every nondegenerate tetrahedron, including boundary points and distances to actual closed triangular faces. No computational proof dependency. |

**Start with the [complete unrestricted hand proof](research/unrestricted_hand_proof.md).** It contains all proof obligations in one document: the deficit norm theorem, explicit quadratic and polynomial estimates, the minimum-enclosing-ball construction, the classical circumcenter case, the closed-face transfer, strictness, and sharpness.

The proof no longer depends on Clark's interval verifier or the earlier 961-cell facet certificate. Software helped with discovery and checking printed algebraic identities; no program or computation is a premise of the proof. This remains a research proof draft, without independent human peer review or Lean kernel verification.

## Lean 4 source draft

The source draft now covers **all three original tetrahedral inequalities**,
with explicit scripts and no `sorry` or `admit` placeholders. It also contains
the all-face geometric-median hierarchy and centroid refinements.

- [All three inequalities together](ShieldsKazarinoff/Shields.lean).
- [Sharp vertex–face statements](ShieldsKazarinoff/Main.lean).
- [Shields vertex–edge theorem](ShieldsKazarinoff/ShieldsVertexEdge.lean) and [sharpness](ShieldsKazarinoff/ShieldsVertexSharpness.lean).
- [Shields edge–face theorem](ShieldsKazarinoff/ShieldsFacetBounds.lean).
- [Uniform 2.03 refinement](ShieldsKazarinoff/ShieldsFacetRefinement.lean) and its [elementary height lemma](ShieldsKazarinoff/ShieldsFacetHeight.lean).
- [Geometric-median hierarchy](ShieldsKazarinoff/MedianHierarchy.lean), [regular equality](ShieldsKazarinoff/MedianRegular.lean), and [explicit sharpness](ShieldsKazarinoff/MedianSharpness.lean).
- [Centroid variance refinement](ShieldsKazarinoff/CentroidEdges.lean).
- [Formalization scope, module map, and verification status](FORMALIZATION_STATUS.md).
- [Complete source directory](ShieldsKazarinoff).
- [Project entry point](ShieldsKazarinoff.lean), [dependency pin](lakefile.toml), and [Lean toolchain](lean-toolchain).

The tetrahedral targets use `EuclideanSpace ℝ (Fin 3)`, affine independence of
the four vertices, convex hulls for the actual closed edges and triangular
faces, and `Metric.infDist`. All three strict inequalities include every
boundary point. Both the vertex–edge and vertex–face constants have explicit
interior sharpness families and characterizations of admissible constants.
The supporting-plane/closed-face transfer equivalence holds for
`0 < c ≤ 2sqrt(2)`.

**This is an uncompiled draft. No Lean compiler, Lake build, tests, or CI were
run.** Reading the scripts and auditing their structure does not establish
kernel acceptance. The unrestricted higher-dimensional angular, vertex–edge,
and edge–facet results remain research notes. The median and centroid Lean
theorems do apply to arbitrary finite indexed families in finite-dimensional
real inner-product spaces. Regular simplices attain the median coefficient;
the converse classification of all equality configurations remains a research
argument, outside this Lean draft.

## What changed in the unrestricted proof

- The planar deficit inequality now has a hand proof covering every coefficient and boundary case. A degree-ten polynomial is handled by explicit concavity and rational endpoint bounds.
- A minimum enclosing ball selects a base for a constructive supporting-plane proof. Four explicit unit-ball vectors certify every observation point in the tetrahedron simultaneously.
- A new facet stationary theorem makes the supporting-plane-to-closed-face transfer entirely analytic. The transfer works for every constant `0 < kappa <= 2sqrt(2)`.
- The result is strict for every nondegenerate tetrahedron and every point of it, including its boundary; the classical collapsing family proves the constant is optimal.

## Proof notes

- [Shields formalization overview](research/shields_formalization.md): the common angular theorem, both Shields inequalities, explicit sharpness, and the precise generalization scope.
- [Complete unrestricted hand proof](research/unrestricted_hand_proof.md): self-contained proof of the sharp closed-face theorem, with all cases and equality arguments.
- [Supporting-plane construction](research/supporting_plane_hand_proof.md): minimum enclosing ball, explicit dual vectors, and strictness; uses the deficit lemma proved in the complete manuscript.
- [Facet stationary transfer](research/facet_stationary_transfer.md): analytic elimination of every partial side-face support at a facet maximum, plus an arbitrary-dimensional mixed-support identity.
- [Analytic core](research/analytic_core.md): spectral and exact weighted angular inequalities, sharp all-dimensional vertex–edge inequality, codimension-two versus facet inequality.
- [Geometric median hierarchy](research/geometric_median_hierarchy.md): sharp bounds for every face dimension at a geometric median, equality characterization, centroid and near-median refinements.
- [Edge–facet refinements](research/edge_facet_refinements.md): analytic 2.03 coefficient, height-dependent remainder, sharp boundary hierarchy, and reciprocal halfspace formulation.
- [Vertex–facet edge theorem](research/edge_vertex_facet.md): sharp higher-dimensional edge inequality for closed facets, extending Clark's supporting-plane result with endpoint checks.
- [Closed-face transfer](research/closed_face_transfer.md): interior stationary elimination, analytic facet theorem, compactness, and the superseded verification ledger.
- [Historical attack note](research/archive/closed_face_unrestricted_attack.md): earlier partial reductions; retained as an archive, with current status superseding its progress descriptions.

## Research priorities

1. Obtain independent mathematical review of the unrestricted hand proof.
2. Review the Lean source draft and, in a separately authorized checking pass, resolve elaboration and kernel-checking issues.
3. Establish the optimal global edge–face coefficient (candidate 5/2 in dimension three) and its higher-dimensional analogues.
4. Investigate higher-dimensional extensions of the explicit dual-vector construction.

## Attribution and limitations

The classical triangle ingredients, Kazarinoff's 1957 special cases and sharp limiting configuration, and Clark's 2026 sharp edge coefficient are not claimed as new. The analytic replacement for the unrestricted supporting-plane computation, the closed-face transfer, and the explicit dual construction are new to this investigation; historical priority remains provisional. No Lean build, kernel verification, or external peer review has been performed.

- [Klee, Unsolved Problems in Intuitive Geometry, K18](https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=54)
- [N. D. Kazarinoff (1957), pp. 99–104](https://doi.org/10.1307/mmj/1028988999)
- [J. Clark (2026), version 3](https://doi.org/10.5281/zenodo.24635832)
- [Clark's verifier](https://github.com/215philadphia/kazarinoff-verify)

