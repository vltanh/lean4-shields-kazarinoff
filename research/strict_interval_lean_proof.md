# Full source proof of the strict optimal-value interval

Uncompiled Lean draft, 2026-12-13. The final statement is

\[
\boxed{\frac94<\kappa_{\mathrm{optimal}}\le\frac52.}
\]

The optimum is defined from distances to the six **actual closed edges**
and four **actual closed triangular facets** of every nondegenerate
tetrahedron, with the observation point anywhere in its closed convex hull.
It is not an optimum of a substituted normal problem.

The source supplies every premise of the compactness step. It does not
assume the strict normal inequality, a boundary theorem, or the desired
geometric conclusion. It uses no external computation or certificate.
No Lean compiler, elaborator, build, or kernel check has been run.

## 1. Public entry point

Import `ShieldsKazarinoff.OptimalEdgeFaceStrict`, or the repository's root
`ShieldsKazarinoff` module. The final declaration is:

```lean
theorem OptimalEdgeFace.optimalCoefficient_strict_interval :
    (9 / 4 : ℝ) < OptimalEdgeFace.optimalCoefficient ∧
      OptimalEdgeFace.optimalCoefficient ≤ (5 / 2 : ℝ)
```

The namespace prefix in the complete file is `ShieldsKazarinoff`.
The public theorem has no additional hypotheses. The same file gives a
uniform coefficient strictly above `9/4`, a positive uniform gap, the
strictly interior-domain version, and the strict inequality for each
individual tetrahedron. The upper obstruction and the definition of the
genuine optimum remain in the existing optimal-coefficient modules.

## 2. Normalized geometric input

Let `u_i` be four unit vectors, `a_i≥0` normalized balancing weights,
and `h_i≥0` heights with positive total:

\[
\sum_i a_i=1,\qquad \sum_i a_i u_i=0,\qquad H=\sum_i h_i>0.
\]

For each pair, an actual vector `z_ij` is supplied with

\[
u_i\cdot z_{ij}\ge h_i,\quad
u_j\cdot z_{ij}\ge h_j,\quad \|z_{ij}\|=q_{ij}.
\]

Assume `q_ij=q_ji≥0`, and put `Q=Σ_(i<j) q_ij`. The pointwise theorem
proves `Q>(9/4)H` in an arbitrary real inner-product space. No rank
assumption is needed.

## 3. Positive weights and distinct non-antipodal directions

Set `d_ij=‖a_i u_i+a_j u_j‖`. Balance makes complementary pair
denominators equal. Distinct directions and positive weights make every
triangle cap strict: `d_ij<a_i+a_j`.

The algebraic strict Hlawka inequality gives `d_01+d_02+d_03<1`.
Choose `0<ρ<1` greater than this sum and all six ratios
`d_ij/(a_i+a_j)`. Replacing the three denominators by `d/ρ` preserves
every hypothesis of the existing scalar `CutData` theorem. That theorem
has no squared-norm identity as an input.

The original and swapped pair certificates give

\[
Q\ge B:=\sum_{i<j}
\frac{\max(a_ih_i+a_jh_j,a_jh_i+a_ih_j)}{d_{ij}}.
\]

The enlarged-denominator theorem says `ρB≥(9/4)H`. Since `H>0` and
`ρ<1`, it follows that `B>(9/4)H`. The source constructs `ρ`, constructs
the new `CutData`, proves the exact scaling identity, and transports the
ordered-height theorem by a permutation.

## 4. Zero balancing weights: a shorter boundary argument

Relabel a zero weight as `a_3=0`. Write

\[
S=h_0+h_1+h_2,\quad t=h_3,\quad
C=q_{01}+q_{02}+q_{12},\quad
T=q_{03}+q_{13}+q_{23}.
\]

The enclosing core triple satisfies `C≥2S`. When its three weights
`a,b,c` are positive, the swapped pair certificates give coefficient
`b/c+c/b≥2` to the first height, and the corresponding reciprocal sums
to the other two. If a core weight vanishes, the balanced remaining pair
forces its two heights to vanish; ordinary endpoint bounds finish the
same estimate. These zero-denominator cases are included in the source.

Every star edge is at least each endpoint height, so `T≥S` and `T≥3t`.
Consequently

\[
Q=C+T\ge2S+\max(S,3t)\ge\frac94(S+t).
\]

Suppose equality were possible. The bounds `Q≥3S` and `Q≥2S+3t`
force `S=3t`. Equality then forces `T=3t`, each star length to equal
`t`, and each core height to equal `t`. The positive total height gives
`t>0`.

For a feasible star vector, Cauchy–Schwarz now gives

\[
2t\le(u_i+u_3)\cdot z_{i3}\le\|u_i+u_3\|t.
\]

Unit lengths give `‖u_i+u_3‖≤2`; hence `u_i·u_3=1` for all three
core indices. Taking the inner product of their normalized balancing
relation with `u_3` gives the contradiction `0=1`. The zero-weight
case is therefore **strict**.

This argument replaces the stronger normal-boundary `5/2` theorem as a
dependency of the strict interval. Its matrix and degree-18 polynomial
boundary certificate are not needed here.

## 5. Repeated and antipodal directions

If `u_i=u_j`, move weight `a_j` to index `i` and set weight `j` to zero.
The normalized weight sum and the vector balance are preserved.
If `u_i=-u_j`, put weights `1/2,1/2` on that pair and zero on the other
two indices. Both cases reduce to Section 4.

Sections 3–5 exhaust every feasible enclosing quadruple, including all
lower-dimensional configurations and all zero-height patterns.

## 6. Compactness creates a uniform gap

Normalize `Σh_i=1` and bound the six feasible vectors by `‖z_ij‖≤3`.
The data consist of four unit vectors, two closed simplices of weights
and heights, and six closed balls. The balancing and feasibility
constraints define a closed subset `K` of this compact finite product.
The objective `Q` is continuous.

When `K` is nonempty, its attained minimum `m` is strictly greater than
`9/4`. When `K` is empty, any `m>9/4` is a vacuous lower bound. Mathlib's
`IsCompact.exists_forall_le'` handles both cases. The source then sets
`c=min(m,5/2)`, obtaining

\[
9/4<c\le5/2,\qquad Q\ge c\quad\text{on }K.
\]

This produces a **single uniform coefficient**. An individual strict
inequality on a noncompact family would not suffice.

## 7. Transfer to actual edges and facets

Translate the observation point to zero. The existing nearest-closed-facet
construction supplies the unit normals and a normalized nonnegative
balance. The total facet distance `H` is positive. Divide the heights and
nearest-closed-edge vectors by `H`.

If `E/H≤3`, each normalized edge vector has norm at most `3`, all
incident facet inequalities hold, and their norms sum to `E/H`. These
data belong to `K`, so `E/H≥c`. If `E/H>3`, the same inequality follows
from `c≤5/2<3`.

Thus `E≥cH` for every tetrahedron and every point in its closed hull.
Since `c>9/4`, the supremum of valid geometric coefficients is strictly
greater than `9/4`. The existing interior sharpness family supplies the
upper bound `5/2`.

## 8. Source map and scope

| Module | Complete source obligation |
|---|---|
| `NineQuartersStrictCuts` | Strict scalar rescaling, strict geometric caps, arbitrary-height sorting |
| `NineQuartersZeroWeight` | Enclosing core triple, degenerate weights, strict zero-weight theorem |
| `NineQuartersPointwise` | Reweighting repeated and antipodal directions; exhaustive strict normal theorem |
| `NineQuartersCompact` | Closed compact data set, continuous objective, uniform gap by compactness, actual closed-edge transfer |
| `OptimalEdgeFaceStrict` | Discharges the pointwise premise; proves the genuine optimum's strict interval |

This is a complete **source draft**, not a kernel-verified formalization.
It does not compute the positive gap or prove the optimum equals `5/2`.
`FiveHalvesTarget` and `StrictFiveHalvesTarget` remain open proposition
definitions.
