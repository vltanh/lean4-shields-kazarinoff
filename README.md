# Shields–Kazarinoff geometry

Research drafts on the three distance inequalities in Klee's problem K18 and their extensions to finite point configurations and higher-dimensional simplices.

**Status, 12 December 2026:** independent analytic drafts for the vertex–edge and edge–facet inequalities; a proposed computer-assisted transfer of the supporting-plane Kazarinoff result to actual closed triangular faces. This is not an announcement of a fully independently verified or formally checked proof of Kazarinoff's conjecture.

Let \(D_j(P)\) be the sum of distances to the **closed** \(j\)-dimensional faces of a nondegenerate simplex. In a tetrahedron the targets are
\[
D_0>D_1,\quad D_1>2D_2,\quad D_0>2\sqrt2 D_2.
\]

| Result | Status |
|---|---|
| Sharp vertex–edge inequality in every dimension; real-weight matrix version | Analytic proof draft |
| Exact fixed-weight half-angle maximum and extremizers | Analytic proof draft |
| Sharp centroid/geometric-median and circumcenter vertex–edge bounds | Analytic proof draft |
| Codimension-two/facet inequality in every dimension; tetrahedral coefficient 2.03 | Analytic proof draft |
| Sharp edge–facet coefficient 5/2 on the edge skeleton | Analytic proof draft |
| Sharp boundary-face hierarchy in all dimensions | Analytic proof draft |
| Sharp vertex–closed-facet edge constant in every dimension | Analytic extension of Clark's supporting-plane edge theorem |
| Closed-face/supporting-plane transfer and equality of universal optimal constants | Proposed proof; depends on a facet-boundary certificate whose raw files were not recovered |
| Full closed-face Kazarinoff inequality at 2√2 | Conditional on the transfer and Clark's supporting-plane proof |
| Purely analytic unrestricted Kazarinoff | Open in this work |
| Sharp unrestricted edge–facet constant 5/2 | Open in this work |

## Reading order

1. [Sharp angular and Shields inequalities](proofs/shields-angular.md)
2. [Edge–facet and higher-dimensional hierarchies](proofs/edge-facet.md)
3. [Additional simplex results](proofs/simplex-generalizations.md)
4. [Closed-face transfer](proofs/kazarinoff-transfer.md)
5. [Literature, verification ledger, and analytic roadmap](research/status-and-roadmap.md)
6. [Recovered earlier unrestricted-attack note](research/closed_face_unrestricted_attack.md) (historical snapshot, predating the transfer; its status statements refer to that stage).

The proofs are research drafts, not Lean proofs. No Lean kernel check is claimed. The main goals are rigorous mathematical review, removal of both computational dependencies, and only then formalization. The original sharp constant and limiting right-isosceles configuration are credited to the Kazarinoff literature. Clark's 2026 computer-assisted supporting-plane proof and sharp higher-dimensional edge theorem are credited to him. Historical priority of our other results remains provisional.
