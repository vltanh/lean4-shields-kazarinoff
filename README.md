# Shields and Kazarinoff inequalities, in Lean 4

[![Lean Action CI](https://github.com/vltanh/lean4-shields-kazarinoff/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/vltanh/lean4-shields-kazarinoff/actions/workflows/lean.yml?query=branch%3Amain)

How do the sums of distances from a point in a simplex to its vertices, edges, and facets compare? For a tetrahedron, Klee's problem K18 asks for strict inequalities between these sums. The Lean proofs give the sharp Kazarinoff vertex-to-facet factor **$2\sqrt{2}$**, the sharp Shields vertex-to-edge coefficient, and the interval **$9/4 < \kappa \le 5/2$** for the optimal universal edge-to-facet coefficient. The observation point may lie on the boundary, and distances are to closed faces. [Manuscript (PDF)](docs/paper/main.pdf) · [Manuscript source](docs/paper/) · [Klee, K18](https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=54)

![Tetrahedron and cross section showing the perpendicular foot H outside the closed face ABC and the closest point Q on edge AB. The segment PQ is longer than PH.](docs/figures/closed-face-distance.svg)

*For the shaded face $F$, the perpendicular foot $H$ falls outside the triangle. Its closest point $Q$ lies on $AB$, so the term in $D_2$ is $\lvert PQ\rvert$. The supporting-plane term is $\lvert PH\rvert$.*

## Definitions

Let $V_0,\ldots,V_n$ be affinely independent, and let $P$ belong to their closed convex hull. For a set $S$ of vertex indices, let $F_S$ be the convex hull of the vertices indexed by $S$. Write $d(P,F_S)$ for the distance from $P$ to $F_S$. The sum of distances to the closed $k$-faces is

$$
D_k(P)=\sum_{|S|=k+1}d(P,F_S).
$$

For a finite indexed family of $N$ points, a geometric median minimizes $D_0$. The same face sum uses hulls of indexed subsets, including when the points are affinely dependent or repeated. [Tetrahedral definitions](ShieldsKazarinoff/Common.lean) · [Indexed face sums](ShieldsKazarinoff/FiniteGeometry.lean) · [Geometric medians](ShieldsKazarinoff/MedianBalance.lean)

## Results

The Challenge uses convex hulls and metric infimum distance. The Solution proves the statements in the namespace `ShieldsKazarinoffChallenge`. [Challenge](Palomar/Challenge.lean) · [Solution](Palomar/Solution.lean) · [Result and proof map](docs/results.md)

| Declaration | Statement |
| --- | --- |
| `tetrahedron_inequalities` | In a closed tetrahedron, $D_0>2\sqrt{2}\,D_2$, $D_0>D_1$, and $D_1>(203/100)D_2$. |
| `tetrahedron_vertex_facet_sharpness` | The coefficient $2\sqrt{2}$ is optimal even with $P$ strictly interior. |
| `tetrahedron_edge_facet_uniform_gap` | A single coefficient $9/4+\varepsilon$ with $0<\varepsilon<1/4$ gives $D_1>(9/4+\varepsilon)D_2$ throughout every closed tetrahedron. |
| `tetrahedron_edge_facet_interior_obstruction` | Every coefficient above $5/2$ fails at a strictly interior point. |
| `tetrahedron_edge_facet_edge_supported_optimum` | On edges and vertices, the best edge-to-facet coefficient is $5/2$. |
| `simplex_shields` | In dimension $n\ge3$, $D_1<\frac{n-1}{2}D_0$ and $D_{n-2}>\frac{n+1}{2}D_{n-1}$. |
| `simplex_vertex_edge_sharpness` | The vertex-to-edge coefficient $\frac{n-1}{2}$ is optimal even with $P$ strictly interior. |
| `median_face_bound` | At a geometric median, for $2\le m<N$, $D_{m-1}\le\frac{\binom Nm}{N}\sqrt{\frac{N-m}{m(N-1)}}D_0$. |
| `median_face_equality` | For positive $D_0$, equality at a median level is equivalent to the centered Gram matrix of a regular simplex. |

The library also gives signed-weight edge estimates, a ridge-to-facet refinement using the positive barycentric support, and centroid bounds with an exact radius-variance remainder for edges. [Weighted edges](ShieldsKazarinoff/ShieldsVertexGeneral.lean) · [Boundary refinement](ShieldsKazarinoff/ShieldsFacetGeneralBoundary.lean) · [Centroid estimates](ShieldsKazarinoff/CentroidEdges.lean)

The exact unrestricted edge-to-facet coefficient is open. Compactness gives a uniform positive gap above $9/4$ without evaluating its size. [Edge-to-facet proof map](docs/results.md#optimal-tetrahedral-edge-to-facet-coefficient)

## Proof outline

A minimum enclosing ball selects a base for the supporting-plane inequality. A quadratic bound on a box controls the norm of a dual vector. The closed-face proof maximizes a ratio of distance sums on a compact normalized domain. The first-variation equations force the closest points at a maximizer to lie on the relevant supporting planes inside their triangular faces. An explicit collapsing family gives sharpness.

![Two tetrahedra of the sharpness family, with C and D closer in the second. A plot shows D0 divided by D2 at the strictly interior point approaching two times the square root of two as epsilon tends to zero.](docs/figures/kazarinoff-sharpness.svg)

*As $\varepsilon\to0$, the edge $CD$ shrinks and the strictly interior point $P_\varepsilon=(0,\varepsilon^2,0)$ approaches the midpoint of $AB$. The distance ratio approaches $2\sqrt2$. [Figure coordinates and generator](docs/figures/)*

For the Shields bounds, half-angle estimates control all vertex pairs, and a two-halfspace estimate compares ridges with facets. At a geometric median, unit-vector balance and finite subset averaging give the hierarchy. The equality conditions determine the centered Gram matrix.

| Stage | Lean |
| --- | --- |
| Deficit bound and supporting-plane certificates | [Deficit](ShieldsKazarinoff/Deficit.lean), [Planes](ShieldsKazarinoff/Planes.lean) |
| Closed-face transfer and interior sharpness | [Transfer](ShieldsKazarinoff/Transfer.lean), [Main](ShieldsKazarinoff/Main.lean) |
| Angular and halfspace estimates | [AngularGeneral](ShieldsKazarinoff/AngularGeneral.lean), [ShieldsFacetGeneral](ShieldsKazarinoff/ShieldsFacetGeneral.lean) |
| Median bounds and equality | [MedianHierarchy](ShieldsKazarinoff/MedianHierarchy.lean), [MedianEquality](ShieldsKazarinoff/MedianEquality.lean) |

## Prior work

Klee records the original closed-face questions. N. D. Kazarinoff proved the vertex-to-facet factor in special configurations and gave the sharp limiting shape. Clark proves the unrestricted supporting-plane bound using interval arithmetic. The manuscript gives an analytic supporting-plane proof and the transfer to closed faces. Chakerian and Klamkin's enclosing unit-vector estimate enters the Shields angular argument. [Literature and formal precedents](docs/prior-work.md)

## Verification

Lean and Mathlib are pinned at `v4.37.0-rc2`. Run from the repository root. [Verification guide](docs/verification.md)

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=Palomar/comparator.json
```

[Comparator configuration](Palomar/comparator.json) · [Palomar metadata](Palomar/formalization.yaml)

## Layout

```text
ShieldsKazarinoff/  geometry, distance inequalities, sharpness, and equality
Palomar/           Challenge, Solution, Comparator configuration, and metadata
docs/              manuscript, result map, prior work, and proof notes
scripts/           axiom audit
```

[Library entry point](ShieldsKazarinoff.lean) · [Repository guide](docs/layout.md)

## Credits

The-Anh Vu-Le maintains the repository. [Credits](docs/CREDITS.md)

## License

[Apache-2.0](LICENSE).
