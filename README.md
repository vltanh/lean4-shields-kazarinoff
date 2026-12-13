# Shields and Kazarinoff inequalities

[![Lean CI](https://github.com/vltanh/lean4-shields-kazarinoff/actions/workflows/lean.yml/badge.svg)](https://github.com/vltanh/lean4-shields-kazarinoff/actions/workflows/lean.yml)

Let $P$ belong to the closed convex hull of a Euclidean simplex with
affinely independent vertices. Write $D_k$ for the sum of distances from $P$
to the closed $k$-dimensional faces.

| Result | Statement and scope |
|---|---|
| Kazarinoff inequality | $D_0>2\sqrt{2}\,D_2$ for tetrahedra. The coefficient is optimal with $P$ strictly interior. [Hand proof](research/unrestricted_hand_proof.md), [Lean statements](ShieldsKazarinoff/Main.lean) |
| Shields vertex-to-edge inequality | $D_1<\tfrac{n-1}{2}D_0$ for an $n$-simplex with $n\ge3$. The coefficient is optimal with $P$ strictly interior. The finite-configuration version includes a signed-weight bound. [Lean statements](ShieldsKazarinoff/ShieldsVertexGeneral.lean), [sharpness](ShieldsKazarinoff/ShieldsVertexGeneralSharpness.lean) |
| Shields and Kazarinoff edge-to-facet inequality | $D_1>\tfrac{203}{100}D_2$ for tetrahedra. In dimension $n\ge3$, $D_{n-2}>\tfrac{n+1}{2}D_{n-1}$. The barycentric support gives a boundary refinement. [Tetrahedral refinement](ShieldsKazarinoff/ShieldsFacetRefinement.lean), [simplex theorem](ShieldsKazarinoff/ShieldsFacetGeneralBoundary.lean) |
| Geometric-median hierarchy | For a geometric median of $N$ indexed points and $2\le m<N$, the sum of distances to the closed convex hulls of the $m$-element subsets is at most $\tfrac{\binom Nm}{N}\sqrt{\tfrac{N-m}{m(N-1)}}$ times the sum of vertex distances. Positive-radius equality characterizes a centered regular simplex. [Bound](ShieldsKazarinoff/MedianHierarchy.lean), [equality](ShieldsKazarinoff/MedianEquality.lean) |
| Centroid and barycentric bounds | The centroid edge estimate includes an exact radius-variance remainder. The facet estimates use barycentric witnesses. [Edges](ShieldsKazarinoff/CentroidEdges.lean), [facets](ShieldsKazarinoff/CentroidFacets.lean) |

The [proof map](FORMALIZATION_STATUS.md) lists the formal statements and
research arguments. [Prior work](docs/ShieldsKazarinoff/PRIOR_WORK.md)
traces Klee K18, Kazarinoff's special cases, Clark's computer-assisted
supporting-plane result, and related simplex and median inequalities.
The closed-face proof uses a minimum enclosing ball and an analytic transfer
from supporting planes. [Transfer argument](research/closed_face_transfer.md),
[Lean proof map](research/lean_transfer_status.md).

## Verification

Run from the repository root.

```sh
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/ShieldsKazarinoff/comparator.json
```

The [Challenge](palomar/ShieldsKazarinoff/Challenge.lean) states the inequalities
using Mathlib's metric infimum distance and convex hulls. The
[Solution](palomar/ShieldsKazarinoff/Solution.lean) supplies the proofs.
[Palomar metadata](palomar/ShieldsKazarinoff/formalization.yaml).
