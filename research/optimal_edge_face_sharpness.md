# The sharp upper obstruction and the exact edge-domain value

This note proves that the universal edge-to-closed-face coefficient cannot
exceed `5/2`, including when observation points must be strictly interior.
It also determines the exact coefficient on tetrahedron edges and vertices.
The unrestricted lower inequality with coefficient `5/2` is a separate
problem and is not proved by this construction.

The accompanying Lean files are uncompiled source drafts. No Lean, Lake,
compiler, build, evaluator, tests, or CI were run.

## 1. An explicit nondegenerate tetrahedron

For `0 < ε < 1/2`, take

$$
A=(-\varepsilon^{-1},0,0),\quad
B=(\varepsilon^{-1},0,0),\quad
C=(0,-\varepsilon,1),\quad
D=(0,\varepsilon,1).
$$

The first edge is long and horizontal. The opposite edge is short, with
midpoint one unit above the origin. The four vertices are affinely
independent for every positive `ε`.

Use the strictly interior observation point

$$P_\varepsilon=(0,0,\varepsilon).$$

Its barycentric coefficients are

$$
\left(\frac{1-\varepsilon}{2},\frac{1-\varepsilon}{2},
      \frac{\varepsilon}{2},\frac{\varepsilon}{2}\right).
$$

All are positive. The Lean proof supplies the affine coordinate formulas
for an arbitrary nearby point `X=(x,y,z)`:

$$
\left(\frac{1-z-\varepsilon x}{2},
      \frac{1-z+\varepsilon x}{2},
      \frac{z-y/\varepsilon}{2},
      \frac{z+y/\varepsilon}{2}\right).
$$

They are continuous, sum to one, and reconstruct `X`. Their common positive
set is an open neighborhood of `Pε` contained in the tetrahedron, proving
actual interior membership without assuming an interior certificate.

## 2. Five units bound the edge sum

Let `D₁` be the sum of distances to the six actual closed edges. The origin
is on `AB`, and `(0,0,1)` is on `CD`, giving respective upper bounds `ε`
and `1-ε`. Each of the four remaining edges contains either `C` or `D`.
Those endpoints have distance

$$\sqrt{\varepsilon^2+(1-\varepsilon)^2}\leq1$$

from `Pε`, since `0≤ε≤1`. Consequently

$$D_1\leq\varepsilon+(1-\varepsilon)+4=5.$$

These are witnesses in the closed segments; no supporting-line distance
is substituted for a segment distance.

## 3. Two nearly unit facet distances

The linear functional with vector `n₊=(ε,0,1)` equals one at `B,C,D`, and
therefore on their entire closed triangular face. The vector
`n₋=(-ε,0,1)` does the same for `A,C,D`. Both satisfy

$$\|n_\pm\|=\sqrt{1+\varepsilon^2}\leq1+\varepsilon,
\qquad n_\pm\cdot P_\varepsilon=\varepsilon.$$

For any point `X` of the relevant closed face, Cauchy–Schwarz yields

$$
1-\varepsilon
=n_\pm\cdot(X-P_\varepsilon)
\leq(1+\varepsilon)\|X-P_\varepsilon\|.
$$

Thus, with `D₂` the sum of distances to the four closed faces,

$$
D_2\geq\frac{2(1-\varepsilon)}{1+\varepsilon}
\geq2-4\varepsilon.
$$

The other two face distances are only bounded below by zero; their exact
values are unnecessary.

## 4. Every coefficient above `5/2` fails in the interior

Fix `c>5/2` and choose

$$
0<\varepsilon<
\min\!\left(\frac12,\frac{2c-5}{4c}\right).
$$

Then

$$
D_1\leq5< c(2-4\varepsilon)\leq cD_2.
$$

This is a direct finite estimate for each proposed coefficient, rather than
an appeal to an unevaluated limiting ratio. It proves the upper obstruction
`c≤5/2` for every universal lower inequality `cD₂≤D₁`, even on the strictly
interior domain.

Source: [OptimalEdgeFaceSharpness.lean](../ShieldsKazarinoff/OptimalEdgeFaceSharpness.lean).
The main declaration is `edge_face_interior_upper_obstruction`; its
universal-coefficient corollaries are
`edge_face_interior_coefficient_le_five_halves` and
`edge_face_universal_coefficient_le_five_halves`.

## 5. The exact answer on edges and vertices

The same tetrahedron with observation point zero has precisely two positive
opposite-facet distances: its barycentric support is `{A,B}`. Elementary
witnesses give

$$D_1\leq5+4\varepsilon,\qquad D_2\geq2-2\varepsilon.$$

For any `c>5/2`, choosing

$$0<\varepsilon<\frac{2c-5}{4+2c}$$

gives `D₁<cD₂` on this edge-interior family.

Conversely, the existing boundary theorem says that if at most two opposite
closed-facet distances are positive, then `D₁>(5/2)D₂`. The source identifies
positive facet distances with positive barycentric coordinates, so this is
the one-dimensional skeleton of the tetrahedron. Combining the lower bound
and the new sharpness construction gives

$$
\bigl[cD_2\leq D_1\text{ for every such edge or vertex point}\bigr]
\quad\Longleftrightarrow\quad c\leq\frac52.
$$

Source: [OptimalEdgeFaceSharpnessBoundary.lean](../ShieldsKazarinoff/OptimalEdgeFaceSharpnessBoundary.lean).
The main declaration is `edge_supported_bound_iff`.

## 6. Scope

These results establish the upper endpoint and completely settle the
edge/vertex restriction. A proof that every interior and facet-interior
point satisfies the `5/2` lower inequality is still needed to identify
`5/2` as the unrestricted optimum. The interior upper obstruction alone
does not establish that lower bound.
