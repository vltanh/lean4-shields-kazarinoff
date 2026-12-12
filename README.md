# Shields–Kazarinoff geometry

Research drafts for the distance inequalities in Klee's problem K18 and their generalizations to simplices and finite point sets. All face distances in our geometric statements are distances to **closed faces**, not just their supporting planes.

## Status (2026-12-12)

| Problem | Current status |
|---|---|
| K18(ii), Shields: vertex–edge | Independent analytic proof draft; sharp generalization to every dimension |
| K18(iii), Shields–Kazarinoff: edge–face | Independent analytic proof draft, strengthened to D1 > 2.03 D2 |
| K18(i), Kazarinoff: vertex–face | Conditional unrestricted closed-face transfer from Clark's supporting-plane claim, also depending on a facet-boundary lemma previously checked computationally. Not a self-contained verified proof. |

The earlier session reported 79 of 80 initial regions passing a hardened replay of Clark's verifier before interruption. The replay logs and the separate 961-rectangle boundary certificate/checker were not recovered. We do not count these reports as reproducible verification. The goal is to remove both computational dependencies through analytic arguments.

## Proof notes

- [Analytic core](research/analytic_core.md): spectral and exact weighted angular inequalities, sharp all-dimensional vertex–edge inequality, codimension-two versus facet inequality.
- [Geometric median hierarchy](research/geometric_median_hierarchy.md): sharp bounds for every face dimension at a geometric median, equality characterization, centroid and near-median refinements.
- [Edge–facet refinements](research/edge_facet_refinements.md): analytic 2.03 coefficient, height-dependent remainder, sharp boundary hierarchy, and reciprocal halfspace formulation.
- [Vertex–facet edge theorem](research/edge_vertex_facet.md): sharp higher-dimensional edge inequality for closed facets, extending Clark's supporting-plane result with endpoint checks.
- [Closed-face transfer](research/closed_face_transfer.md): analytic stationary elimination, compactness transfer, boundary lemma dependency, and verification-status ledger.
- [Historical attack note](research/archive/closed_face_unrestricted_attack.md): earlier partial reductions; retained as an archive, with current status superseding its progress descriptions.

## Research priorities

1. Prove the facet-boundary deficit lemma by hand or replace it with an analytic argument.
2. Prove the unrestricted Kazarinoff supporting-plane or closed-face inequality analytically, exploiting the stationary characterization instead of exhaustive subdivision.
3. Establish the optimal global edge–face coefficient (candidate 5/2 in dimension three) and its higher-dimensional analogues.
4. Formalize the independently proved analytic results in Lean 4.

## Attribution and limitations

The classical triangle ingredients, Kazarinoff's 1957 special cases and sharp limiting configuration, and Clark's 2026 sharp edge coefficient are not claimed as new. The new-to-this-investigation results are the independent analytic generalizations and the closed-face extensions/reductions, with literature priority still provisional. No Lean build, kernel verification, or external peer review has been performed.

- [Klee, Unsolved Problems in Intuitive Geometry, K18](https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=54)
- [N. D. Kazarinoff (1957), pp. 99–104](https://doi.org/10.1307/mmj/1028988999)
- [J. Clark (2026), version 3](https://doi.org/10.5281/zenodo.24635832)
- [Clark's verifier](https://github.com/215philadphia/kazarinoff-verify)
