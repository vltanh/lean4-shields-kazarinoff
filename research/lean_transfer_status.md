# Closed-face transfer: source draft

The public API is `closed_face_strict_of_plane_strict` in
`ShieldsKazarinoff/Transfer.lean`. It takes the universal strict
supporting-plane inequality at `kappa = 2 * Real.sqrt 2` and returns the
universal strict inequality for distances to the actual closed triangular
faces. Both statements include observation points on the closed boundary.

The file also drafts nonstrict and strict equivalences for every constant
`0 < c ≤ kappa`. The final compactness and normalization argument has
explicit proof scripts, including degenerate maximizing configurations.

## Proof organization

- `TransferAlgebra`: the scalar Gram obstruction, the quantitative edge
  remainder, and an acyclic support-graph lemma valid for arbitrary index
  types. No finite search over support patterns is used in that lemma.
- `TransferProjection`: actual nearest points and barycentric coefficients,
  projection inequalities, complementarity, uniqueness, equality with the
  plane distance for a full projection row, and the envelope derivative.
- `TransferTriangle`: the classical weighted triangle inequality. A Gram
  determinant calculation and a scalar square completion replace angles.
  Zero vertices are handled directly; zero barycentric coefficients are
  retained, so no limiting argument is needed.
- `TransferBoundary`: edge estimates and the boundary-valid geometric Gram
  coordinate reduction.
- `TransferStrata`: the exhaustive barycentric classification into edge,
  facet, and full-interior cases.
- `TransferCoplanar`: move in both directions along an affine dependence to
  obtain two enclosing faces, then use their common edge and the midpoint
  of the opposite pair. Repeated vertices and collapsed configurations are
  included.
- `TransferStationary`: derive the first-variation equations on the two
  open strata, rather than assuming those equations in the final theorem.
- `TransferSupportCore`, `TransferGramSupport`, and `TransferSupport`: row
  and column support bounds, radius ordering of extra zeros, stress
  positivity, the complementary-row contradiction, and the two stationary
  classifications.
- `Transfer`: the universal implication, converse, and strict versions.

The support proofs use a direct affine-dependence identity: every linear
relation among the vertices is a scalar multiple of the enclosing
barycentric relation. This avoids an additional matrix-rank theorem. The
facet proof includes the full, zero-height base row in the support matrix;
mixed stress positivity then allows the same graph argument as the interior
case.

## Verification boundary

These are Lean source drafts. No Lean elaboration, compilation, build,
kernel check, or automated test was run. Mathematical and source review do
not establish that the files compile. The absence of an explicit admission
in a source file is not a claim that its proof has been accepted by Lean.

This note describes the proof organization, not a novelty or priority claim.
The weighted triangle inequality is a classical ingredient. The proposed
closed-face transfer and its exact relation to earlier work still require
independent mathematical review and, separately, eventual Lean checking.
