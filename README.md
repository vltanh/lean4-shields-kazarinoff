# Shields and Kazarinoff inequalities

Distance inequalities for tetrahedra, simplices, and finite point configurations. For a simplex and a point (P) in its closed convex hull, (D_k(P)) is the sum of distances to its closed (k)-dimensional faces.

| Topic | Statements and arguments |
|---|---|
| Klee K18 and the tetrahedral inequalities | [Tetrahedral statements](ShieldsKazarinoff/Shields.lean), [analytic argument](research/closed_face_transfer.md) |
| Higher-dimensional Shields inequalities | [Simplex statements](ShieldsKazarinoff/ShieldsGeneral.lean), [angular estimates](research/analytic_core.md) |
| Sharpness and related inequalities | [Proof inventory](FORMALIZATION_STATUS.md), [boundary and quantitative estimates](proofs/edge-facet.md), [distinguished points and edge estimates](proofs/simplex-generalizations.md) |
| Kazarinoff transfer and its development | [Closed-face transfer](research/closed_face_transfer.md), [certificate-based approach](proofs/kazarinoff-transfer.md), [research archive](research/archive/closed_face_unrestricted_attack.md) |

The [prior work](docs/ShieldsKazarinoff/PRIOR_WORK.md) records the formulation of Klee K18, the supporting-plane literature, and related work on higher-dimensional simplices.

Run `lake build` from the repository root.
