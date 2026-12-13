# Shields–Kazarinoff geometry

Research drafts for the distance inequalities in Klee's problem K18 and their generalizations to simplices and finite point sets. All face distances in our geometric statements are distances to **closed faces**, not just their supporting planes.

## Status (2026-12-12)

| Problem | Current status |
|---|---|
| K18(ii), Shields: vertex–edge | Independent analytic proof draft; sharp generalization to every dimension |
| K18(iii), Shields–Kazarinoff: edge–face | Independent analytic proof draft, strengthened to D1 > 2.03 D2 |
| K18(i), Kazarinoff: vertex–face | Complete analytic proof draft of the sharp inequality `D0 > 2sqrt(2) D2`, for every point of every nondegenerate tetrahedron, including boundary points and distances to actual closed triangular faces. No computational proof dependency. |

**Start with the [complete unrestricted hand proof](research/unrestricted_hand_proof.md).** It contains all proof obligations in one document: the deficit norm theorem, explicit quadratic and polynomial estimates, the minimum-enclosing-ball construction, the classical circumcenter case, the closed-face transfer, strictness, and sharpness.

The proof no longer depends on Clark's interval verifier or the earlier 961-cell facet certificate. Software helped with discovery and checking printed algebraic identities; no program or computation is a premise of the proof. This remains a research proof draft, without independent human peer review or Lean kernel verification.

## Lean 4 source draft

The unrestricted sharp closed-face theorem now has a complete Lean 4 source
draft: 47 Lean files with explicit scripts for every proof branch and no
`sorry` or `admit` placeholders.

- [Public statements and final composition](ShieldsKazarinoff/Main.lean).
- [Formalization scope, module map, and verification status](FORMALIZATION_STATUS.md).
- [Complete source directory](ShieldsKazarinoff).
- [Project entry point](ShieldsKazarinoff.lean), [dependency pin](lakefile.toml), and [Lean toolchain](lean-toolchain).

The target uses `EuclideanSpace ℝ (Fin 3)`, affine independence of the four
vertices, convex hulls for the actual closed triangular faces, and
`Metric.infDist`. It includes the strict inequality at every boundary point,
the sharp interior degeneration, characterization of all admissible constants,
and the universal supporting-plane/closed-face transfer equivalence for
`0 < c ≤ 2sqrt(2)`.

**This is an uncompiled draft. No Lean compiler, Lake build, tests, or CI were
run.** Reading the scripts and auditing their structure does not establish
kernel acceptance. The separate higher-dimensional results below remain
research notes; the Lean development in this delivery targets the unrestricted
tetrahedral vertex–face theorem and its transfer and sharpness results.

## What changed in the unrestricted proof

- The planar deficit inequality now has a hand proof covering every coefficient and boundary case. A degree-ten polynomial is handled by explicit concavity and rational endpoint bounds.
- A minimum enclosing ball selects a base for a constructive supporting-plane proof. Four explicit unit-ball vectors certify every observation point in the tetrahedron simultaneously.
- A new facet stationary theorem makes the supporting-plane-to-closed-face transfer entirely analytic. The transfer works for every constant `0 < kappa <= 2sqrt(2)`.
- The result is strict for every nondegenerate tetrahedron and every point of it, including its boundary; the classical collapsing family proves the constant is optimal.

## Proof notes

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

