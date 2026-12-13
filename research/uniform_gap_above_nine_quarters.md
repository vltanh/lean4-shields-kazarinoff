# A uniform analytic gap above nine quarters

Research proof draft, 2026-12-13. This note proves

\[
\boxed{\frac94<\kappa_{\rm optimal}\le\frac52.}
\]

The left inequality is stronger than saying that every individual
tetrahedron satisfies a strict nine-quarters inequality: it says that a
single larger coefficient works for all tetrahedra and all observation
points. The proof does **not** give a numerical value for that larger
coefficient. In particular, it does not prove that the optimum is `5/2`.

The argument uses only finite-dimensional compactness and the existing
analytic normal-boundary and scalar-cut theorems. No numerical search or
external certificate is a premise. The complete uncompiled Lean source is
now assembled in `OptimalEdgeFaceStrict.lean`. Its shorter pointwise
boundary argument and source dependency map are in
[strict_interval_lean_proof.md](strict_interval_lean_proof.md).
No Lean compiler or kernel check has been run.

## 1. The normalized normal problem

Let `u_1,...,u_4` be unit vectors in `R^3`, and let

\[
h_i\ge0,\qquad \sum_i h_i=1,
\qquad \alpha_i\ge0,\qquad \sum_i\alpha_i=1,
\qquad \sum_i\alpha_i u_i=0.
\tag{1}
\]

For each of the six unordered pairs choose a vector `z_ij` satisfying

\[
\langle u_i,z_{ij}\rangle\ge h_i,
\qquad \langle u_j,z_{ij}\rangle\ge h_j.
\tag{2}
\]

Write `Z=sum_(i<j) ||z_ij||`. Two earlier analytic results apply to these
actual feasible pair vectors:

1. If the normals span at most a plane, or zero is on the boundary of
   their convex hull, then `Z >= 5/2`. This is the complete boundary
   theorem in [global_geometric_closure.md](global_geometric_closure.md).
   It includes an enclosing planar triple with an arbitrary oblique fourth
   normal, an antipodal enclosing pair, and repeated normal directions.
2. If the normals span `R^3` and zero is in the interior of their convex
   hull, then `Z > 9/4`. The next section gives a short derivation from the
   scalar cut theorem, independently of equality cases in its individual
   estimates.

These alternatives exhaust (1). In the second alternative, the four
normals are affinely independent, and their unique normalized balancing
relation has every coefficient positive.

## 2. A strict scalar-cut certificate in the full-rank case

Suppose the second alternative holds. Set `Y_i=alpha_i u_i` and

\[
d_1=\|Y_1+Y_2\|=\|Y_3+Y_4\|,
\quad d_2=\|Y_1+Y_3\|=\|Y_2+Y_4\|,
\quad d_3=\|Y_1+Y_4\|=\|Y_2+Y_3\|.
\]

The balancing relation also gives
`alpha_i=||sum_(j!=i) alpha_j u_j||<=1-alpha_i`, so every weight is at
most `1/2`, as required by `CutData`.

Every `d_r` is positive. No two normals coincide or are antipodal:
either event, together with the positive balance, would force their span
to have dimension at most two. Consequently all six upper triangle caps
are strict:

\[
d_{ij}<\alpha_i+\alpha_j,
\qquad d_{ij}<\alpha_k+\alpha_l
\quad(\{i,j,k,l\}=\{1,2,3,4\}).
\tag{3}
\]

The exact identity proved in
[edge_face_nine_quarters.md](edge_face_nine_quarters.md) gives

\[
1-(d_1+d_2+d_3)
=\sum_{ij\mid kl}
 (\alpha_i+\alpha_j-d_{ij})
 (\alpha_k+\alpha_l-d_{ij})>0.
\tag{4}
\]

Choose a real number `rho` satisfying

\[
\max\!\left\{d_1+d_2+d_3,
 \frac{d_{ij}}{\alpha_i+\alpha_j}:i<j\right\}<\rho<1.
\tag{5}
\]

The complementary pair caps are included among these six ratios. Put
`d'_r=d_r/rho`. Then the unchanged weights and the three enlarged
denominators satisfy **every hypothesis of the scalar `CutData` theorem**:
the denominators are positive, their sum is at most one, and each is at
most both corresponding pair sums. The squared-norm identity is not a
hypothesis of that scalar theorem; its role was to establish (4) for the
original geometric data. Thus the rescaled denominators need not arise
from a second geometric configuration.

For the original dual-witness sum

\[
B(\alpha,d,h)=
\sum_{i<j}
 \frac{\max\{\alpha_i h_i+\alpha_jh_j,
                    \alpha_jh_i+\alpha_ih_j\}}{d_{ij}},
\]

the cut theorem and homogeneity give

\[
Z\ge B(\alpha,d,h)
=\frac1\rho B(\alpha,d',h)
\ge\frac9{4\rho}\sum_i h_i
>\frac94.
\tag{6}
\]

The first inequality follows by evaluating the original and swapped
unit dual vectors on each feasible `z_ij`. Zero individual heights cause
no problem because their total is one.

## 3. A compact problem with actual feasible vectors

Let `K` be the set of all tuples `(u,h,alpha,z)` satisfying (1)--(2) and
the additional six bounds

\[
\|z_{ij}\|\le3.
\tag{7}
\]

This is a closed subset of a finite product of four unit spheres, two
closed simplices, and six closed Euclidean balls. It is therefore compact.
The function `Z` is continuous on `K`.

The set is nonempty. For orthonormal `e_1,e_2`, take

\[
(u_1,u_2,u_3,u_4)=(e_1,-e_1,e_2,e_2),
\quad (h_1,h_2,h_3,h_4)=(0,0,1/2,1/2),
\quad (\alpha_1,\alpha_2,\alpha_3,\alpha_4)=(1/2,1/2,0,0).
\]

Choose `z_12=0` and each of the other five pair vectors equal to
`e_2/2`. All constraints hold and `Z=5/2`.

Let

\[
m=\min_K Z.
\]

Every tuple of `K` satisfies `Z>9/4`: use the boundary theorem in the
first alternative of Section 1 and (6) in the second. Since the minimum
is attained, this yields the uniform strict bound

\[
\boxed{\frac94<m\le\frac52.}
\tag{8}
\]

Pointwise strictness alone would not justify (8) on a noncompact domain.
Including the six bounded feasible vectors is the compactness step that
prevents that mistake. It also avoids any convention about the distance
to an empty two-halfspace intersection.

## 4. Transfer to every actual tetrahedron

For a nondegenerate tetrahedron `T` and `P` in its closed hull, let `E`
be the sum of its six closed-edge distances and `H` the sum of its four
closed-facet distances. One has `H>0`.

Translate `P` to zero and divide all position vectors by `H`. The
nearest-closed-facet construction already proved in this repository gives
the unit normals, balancing weights, and normalized heights in (1).
For every pair of facets, take the closest point on their actual
complementary closed edge as `z_ij`. The nearest-facet supporting
inequalities give (2), and

\[
\sum_{i<j}\|z_{ij}\|=E/H.
\]

If `E/H<=3`, all six vectors satisfy (7), so `E/H>=m`. If `E/H>3`,
the same conclusion follows from `m<=5/2`. Thus the **same** number `m`
works for every tetrahedron and every observation point:

\[
E\ge mH,\qquad m>9/4.
\tag{9}
\]

In particular, with `delta=m-9/4>0`, the universal coefficient can be
increased to `9/4+delta`. The previously proved sharp upper obstruction
still gives `kappa_optimal<=5/2`, proving the stated strict bracket.

## 5. Limits of the result

This proof establishes existence of a uniform positive improvement; it
does not calculate `delta`, prove `m=5/2`, or determine the actual
tetrahedral optimum. The smallest normal-halfspace coefficient could in
principle differ from the actual-edge coefficient. The earlier closed
facet/supporting-plane transfer keeps the actual-edge numerator and does
not identify it with the halfspace relaxation.

The existing Lean theorem `optimalCoefficient_interval` retains the weaker
closed bracket for compatibility. The new
`OptimalEdgeFace.optimalCoefficient_strict_interval` has a complete
uncompiled source proof of the strict bracket. Its pointwise normal theorem
uses the shorter zero-weight argument in the source guide and therefore
does not depend on formalizing the full normal-boundary `5/2` theorem.
