# Exact critical-point reduction for the remaining halfspace problem

Research note, 2026-12-12. The unrestricted coefficient `5/2` is **not
proved in this note**. The results below isolate the smooth full-rank
critical system and exclude the regular configuration as a local minimum.
They are analytic arguments; no Lean compiler or build was run.

## 1. Setup and differentiability

Let four unit vectors `u_i` span `R^3` and positively enclose zero:

\[
\sum_i\alpha_i u_i=0,\qquad \alpha_i>0,\qquad\sum_i\alpha_i=1.
\]

The relation is unique after normalization. No two normals coincide or
are antipodal: either event, together with the positive relation, would
force their total span to have dimension at most two. Thus
`-1<s_ij=u_i·u_j<1` for every pair.

For nonnegative heights `h_i`, not all zero, let `q_ij` denote the exact
two-halfspace distance in `optimal_halfspace_attack.md`. Each positive
distance has unique nonnegative dual coefficients `lambda_ij,lambda_ji`
such that

\[
\|\lambda_{ij}u_i+\lambda_{ji}u_j\|=1,\qquad
q_{ij}=h_i\lambda_{ij}+h_j\lambda_{ji}.
\]

In the two-active case these are

\[
\lambda_{ij}={h_i-s_{ij}h_j\over(1-s_{ij}^2)q_{ij}},
\qquad
\lambda_{ji}={h_j-s_{ij}h_i\over(1-s_{ij}^2)q_{ij}}.
\]

In the one-active case the coefficients are `(1,0)` or `(0,1)`.
The pair distance is continuously differentiable through the switch,
and direct differentiation gives

\[
\partial_{h_i}q_{ij}=\lambda_{ij},\qquad
\partial_{s_{ij}}q_{ij}=-q_{ij}\lambda_{ij}\lambda_{ji}.
\tag{1}
\]

A pair with both heights zero is identically zero as the normals vary;
give it the derivative weight `k_ij=0` below.

## 2. Normal stationarity forces a rank-one stress

Put `Q=sum q_ij`, `H=sum h_i`, and

\[
k_{ij}=q_{ij}\lambda_{ij}\lambda_{ji}\ge0.
\]

Suppose the configuration is stationary under changes of the unit
normals, with the heights fixed. Positive enclosure and full rank are
open conditions, so every tangent variation of the four unit normals is
permitted locally. Equation (1) implies

\[
\sum_{j\ne i} k_{ij}u_j=\sigma_i u_i
\tag{2}
\]

for some real `sigma_i`. Let `U` be the matrix with columns `u_i`, and
let `S` have off-diagonal entries `k_ij` and diagonal entries `-sigma_i`.
Then `US=0`. Every column of `S` lies in `ker U=span(alpha)`. Symmetry of
`S` therefore gives

\[
\boxed{S=\tau\alpha\alpha^{\mathsf T},\qquad
 k_{ij}=\tau\alpha_i\alpha_j.}\tag{3}
\]

Here `tau>0`. Indeed choose an index with positive height. Dotting its
normal with the positive enclosing relation produces some other normal
with negative inner product. That pair has two strictly positive dual
coefficients, even when its other height is zero, so some `k_ij>0`.

Consequently **every pair has two strictly active constraints at a
full-rank stationary normal configuration**. This conclusion is derived,
not assumed in obtaining (3). In particular:

- two zero heights rule out normal stationarity in the full-rank open
  stratum;
- if exactly one height is zero, its normal has strictly negative inner
  product with each of the other three normals;
- switch points with a zero pair dual coefficient cannot be such a
  stationary configuration.

This reduction does not cover a boundary enclosing relation in which an
`alpha_i` vanishes. Such configurations can still span three dimensions.

## 3. Adding stationarity in the heights

Normalize `H=1`, and suppose the positive heights are also stationary
under their sum constraint. Write `kappa=Q/H`. Euler's identity and (1)
give

\[
\sum_{j\ne i}\lambda_{ij}=\kappa\quad(h_i>0).
\tag{4}
\]

If `h_i=0` at a minimum over the whole nonnegative height simplex, the
corresponding row sum is at least `kappa`; equality is not required.
For a two-active pair, subtraction of the explicit coefficient formulas
gives the useful ordering identity

\[
\lambda_{ij}-\lambda_{ji}
 ={h_i-h_j\over(1-s_{ij})q_{ij}}.
\tag{5}
\]

Thus the larger directed coefficient always points from the larger
height. Arbitrary cyclic assignments of asymmetric pair coefficients are
not compatible with this critical system.

Multiplying `h_i=q_ij(lambda_ij+s_ij lambda_ji)` by `lambda_ij`, summing,
and using (3) and `sum_j alpha_j s_ij=-alpha_i` yields

\[
\sum_{j\ne i}q_{ij}\lambda_{ij}^{2}
 =\kappa h_i+\tau\alpha_i^{2}.
\tag{6}
\]

Equation (6) also holds for a zero height: its first term is zero
regardless of the row sum. With `v_ij=lambda_ij e_i+lambda_ji e_j`, the
complete matrix identity is

\[
\boxed{\sum_{i<j}q_{ij}v_{ij}v_{ij}^{\mathsf T}
 =\kappa\operatorname{diag}(h)+\tau\alpha\alpha^{\mathsf T}.}
\tag{7}
\]

Changing the sign of the second coordinate in each pair vector gives the
positive semidefinite comparison matrix

\[
C=\kappa\operatorname{diag}(h)
   +2\tau\operatorname{diag}(\alpha_i^2)-\tau\alpha\alpha^{\mathsf T}
 =\sum_{i<j}q_{ij}
 (\lambda_{ij}e_i-\lambda_{ji}e_j)
 (\lambda_{ij}e_i-\lambda_{ji}e_j)^{\mathsf T}\succeq0.
\]

Taking `x_i=alpha_i/(kappa h_i+2tau alpha_i^2)` in `x^T Cx>=0` proves

\[
\boxed{\sum_i {\tau\alpha_i^2\over
                 \kappa h_i+2\tau\alpha_i^2}\le1.}\tag{8}
\]

In the support-three case the zero-height index contributes exactly
`1/2`. These are necessary conditions, not a proof of `kappa>=5/2`.

## 4. The regular critical point has a genuine descent direction

The existing axial family has ratio

\[
R(s,t)={3\over3+t}\left[
 {2\over\sqrt{1+3s^2}}
 +\sqrt{{1+t^2+2st\over1-s^2}}\right],
\qquad0<s<1,\quad t>0.
\]

At `s=1/3,t=1` its normals and heights are regular and equal, and the
ratio is `3sqrt(3)/2`. Take the actual feasible path `t=2-3s`. Its ratio is

\[
f(s)={3\over5-3s}\left[
 {2\over\sqrt{1+3s^2}}+
 \sqrt{{5-8s+3s^2\over1-s^2}}\right].
\]

Ordinary differentiation at `s=1/3` gives

\[
f(1/3)={3\sqrt3\over2},\qquad
f'(1/3)=f''(1/3)=0,\qquad
f'''(1/3)={729\sqrt3\over128}>0.
\]

Equivalently,

\[
f(1/3+\delta)={3\sqrt3\over2}
 +{243\sqrt3\over256}\delta^3+O(\delta^4).
\]

Taking sufficiently small negative `delta` strictly lowers the ratio.
All normals still positively span three dimensions, all heights remain
positive, and all the actual nearest points remain in their corresponding
closed tetrahedral faces, as established for this axial family.
Therefore the regular configuration is **not a local minimum** of the
unrestricted shape-and-point optimization, despite having zero first and
second variations along this path.

## 5. A tempting Hessian-trace argument has the wrong sign

For completeness, the common conformal variation

\[
u_i(t)={u_i+t v\over\|u_i+t v\|},\qquad
h_i(t)=h_i\|u_i+t v\|^2
\]

does not give a negative trace at a critical point. Sum its second
variation of `Q-kappa H` over an orthonormal basis of choices for `v`.
For each active pair put
`s=s_ij`, `D=1-s^2`, `r=lambda_ij lambda_ji`, and `x=Dr`. Its contribution
is exactly

\[
{q_{ij}(1-s)\over D}
\left[6\left(x-{1-s\over2}\right)^2
      +{(3s+1)^2\over2}\right]\ge0.
\tag{9}
\]

This follows by inserting
`q_s=-qr`,
`q_ab=-(s/D+r)/q`, and
`q_ss=q[(1-4sr)/D-r^2]`
into the ordinary chain rule. Thus the trace cannot exclude a local
minimum by being negative. Its vanishing forces regular pair data, but
stationarity alone does not force this trace to vanish. Section 4 uses
the third variation for exactly this reason.

## 6. The remaining implication is not proved

It remains to show that every full-rank positive-enclosure critical
configuration capable of minimizing the ratio has value at least `5/2`,
or to exclude such a minimum by an additional variation. Equations
(3)--(8) are a more constrained system than the original ten-variable
Gram-and-height formulation, but no asserted theorem here supplies that
last inequality.

Numerical searches and stationary-equation solves were used only to
suggest directions. They repeatedly approached the known sharp
two-positive-height degeneration; their full-rank all-positive critical
solutions approached the regular value. They do not establish a
classification of critical points, an exhaustive search, or the desired
unrestricted bound. The exact arguments above do not depend on numerical
output.

## 7. The fifteen-cut certificate cannot itself be strengthened to `5/2`

The new `9/4` proof uses the actual Euclidean identity
`d_1^2+d_2^2+d_3^2=sum alpha_i^2`, Hlawka's inequality, and both original
and swapped balancing-vector certificates. Even retaining all that exact
information does **not** make its fifteen cut bounds valid with `5/2`.
The obstruction already occurs for a full-rank strictly positive basis;
no limiting or singular configuration is needed.

Let `v_1,v_2,v_3` be unit vectors in a horizontal plane with pairwise
inner product `-1/2`, and let `e_3` be the perpendicular unit vector. Put

\[
u_i=\frac{\sqrt{99}}{10}v_i-\frac1{10}e_3
\quad(i=1,2,3),\qquad u_4=e_3,
\]

\[
\alpha_1=\alpha_2=\alpha_3=\frac{10}{33},\qquad
\alpha_4=\frac1{11}=\frac3{33}.
\]

All four normals are unit, span three dimensions, and are affinely
independent. All four weights are positive, sum to one, and satisfy the
enclosing relation, since

\[
\alpha_i u_i=\frac{\sqrt{99}}{33}v_i-\frac1{33}e_3,
\qquad\alpha_4u_4=\frac3{33}e_3,
\qquad\sum_{i=1}^3v_i=0.
\]

Every opposite-pair norm is

\[
d_1=d_2=d_3=\frac{\sqrt{103}}{33}>0.
\]

For example the sum of two core weighted normals has squared norm
`(99+4)/33^2`, because `norm(v_i+v_j)=1`; the sum of one core vector and
the fourth has the same squared norm. In particular all pair triangle
bounds hold, Hlawka is strict, and the exact squared-norm identity reads

\[
\sum_{r=1}^3d_r^2=\frac{309}{1089}
=3\left(\frac{10}{33}\right)^2+\left(\frac3{33}\right)^2.
\]

Nevertheless the full-set cut from `edge_face_nine_quarters.md` is

\[
F(\{1,2,3,4\})=\frac{99}{\sqrt{103}}<10
=\frac52\cdot4,
\]

since `99^2=9801<10300=10^2*103`. A three-element cut also fails the
proposed stronger bound. Omitting any one of the three core indices gives

\[
F(S)=\frac{2(33-10)+(33-3)}{\sqrt{103}}
=\frac{76}{\sqrt{103}}<\frac{15}{2}
=\frac52\cdot3,
\]

because `4*76^2=23104<23175=225*103`.

These comparisons refute a strengthening of **these restricted
certificates**, not the geometric `5/2` inequality. To see the distinction
directly, take all four heights equal to one. The true six pair distances
sum to

\[
Q=\frac{60}{\sqrt{103}}+2\sqrt5>10.
\]

Indeed the three core inner products are `-97/200`, giving pair distances
`20/sqrt(103)`, and the three remaining inner products are `-1/10`, giving
`2sqrt(5)/3`. The strict comparison follows, for example, from
`sqrt(103)<21/2` and `2sqrt(5)>30/7`.

All pair inner products are strictly between `-1` and zero, so there is
no empty-intersection issue. In fact the tetrahedron
`T={x : u_i dot x <= 1 for every i}` has the origin strictly inside it;
the facet feet and edge feet lie in their actual closed faces because
their scalar products with the remaining normals are negative. Thus the
loss in the restricted certificate persists in genuine nondegenerate
tetrahedral geometry. Closing the remaining gap requires additional
pair-distance information or a different global argument.
