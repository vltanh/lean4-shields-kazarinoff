# Supporting-plane Lean draft status

Source-only draft. No Lean compiler, Lake build, test, CI run, or theorem
elaboration has been executed.

## Explicit proof scripts

- `PlanesAlgebra.lean`: determinant form of two-dimensional Cauchy; the
  circumcenter scalar comparison; the complete two-support selection
  inequality including the squared-root comparison.
- `PlanesDual.lean`: actual `Metric.infDist` to unit hyperplanes; affine
  interpolation through barycentric weights; strict and nonstrict dual
  certificate theorems.
- `PlanesBall.lean`: minimum enclosing ball existence; center in the convex
  hull of active vertices by Hilbert projection and a finite perturbation;
  positive support weights and support cardinality 2, 3, or 4.
- `PlanesCircle.lean`: the unit-triple sum bound from nonnegative balancing
  weights, including zero weights. The positive case uses an explicit Heron
  factorization of the Gram matrix.
- `PlanesRepair.lean`: swapped-normal unit vectors; signed affine triangle
  identity; repair of all three base margins; strictness from the radial
  equality case and a nonzero vertical apex component.
- `PlanesFrame.lean`: projected side normals and positive balancing weights
  constructed from actual affine-basis plane equations.
- `PlanesRadial.lean`: positive Heron factor, the vector difference identity,
  the explicit circle center/radius, radial noncollinearity, and identification
  with any supplied circle center using the simplex circumcenter theorem.
- `PlanesSelection.lean`: conversion of the two-support coordinate identities
  into the apex margin; the three-support apex margin from the unit-triple
  bound.
- `PlanesCone.lean`: planar linear dependence; subtraction of a nonzero
  relation to leave two nonnegative cone generators; strict circle projection
  with the equality case ruled out by distinct vertices.
- `PlanesSphere.lean`: the complete four-support circumcenter branch,
  including normalized projection coordinates and the positive barycentric
  ray intersection.
- `PlanesTwoSupport.lean`: antipodality of the two-point support, the intrinsic
  orthonormal coordinate frame, exchange of the two remaining vertices,
  circumcircle coordinates, and exact apex numerator/altitude identities.
- `PlanesCoordinates.lean` (written by the parent agent): construction of
  the oriented plane model from affine-basis coordinates and Riesz duality.

## Current status

All thirteen `Planes*.lean` modules contain complete proof scripts, with no
`sorry`, `admit`, custom axioms, opaque proof assumptions, or native decision
procedures. The previously isolated coordinate obligations P01–P04 have been
replaced by explicit scripts.

`RepairGeometry`, `RadialGeometry`, and the coordinate structures contain
geometric data and incidence/coordinate identities. Their constructors are
provided; none assumes the target supporting-plane inequality or a good apex
margin.

The public unrestricted statements are `supporting_plane_strict` and
`supporting_plane_bound`. This is an uncompiled formalization draft, not a
kernel-checked formalization. Source review has checked the mathematical
dependencies and several API names against the pinned Mathlib source; that
does not establish elaboration or tactic success. The first authorized build
may require syntax, API, coercion, or tactic repairs.
