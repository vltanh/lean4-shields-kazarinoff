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

**2026-12-13 localization.** The complete analytic
[reciprocal-cut theorem](reciprocal_cut_reduction.md) now proves the
desired `5/2` inequality whenever

\[
R=\frac1{d_{12}}+\frac1{d_{13}}+\frac1{d_{14}}\ge10,
\qquad d_{ij}=\|\alpha_i u_i+\alpha_j u_j\|,
\quad \sum_i\alpha_i=1.
\]

Thus a remaining counterexample minimum must have `R<10`, with each
denominator in `(1/5,1/2)` and their sum greater than `9/10`. Proving
that the stationary system above cannot minimize below `5/2` in this
region would close the stronger halfspace route. That implication is
not proved here. The [new compactness argument](uniform_gap_above_nine_quarters.md)
does show that the universal optimum is strictly greater than `9/4`,
with an unspecified uniform margin.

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

## 8. General conformal exponents give exact local obstructions

Work at a stationary configuration from Sections 2--3: the normals form
a full-rank positive basis, and the positive heights are stationary under
their sum constraint. Every pair is strictly active, and at most one
height is zero. For arbitrary real exponents consider

\[
u_i(t)=\frac{u_i+t v}{\|u_i+t v\|},\qquad
h_i(t)=h_i\|u_i+t v\|^{p_i}.
\]

These are admissible small variations in the same open normal stratum;
they preserve every zero height. Let `T` be the sum of the second
variations of `Q-kappa H` over an orthonormal basis of directions `v` in
three dimensions. At a local minimum, `T>=0` for every choice of the
exponents. No stationarity of the zero-height row is required here.

### Derivative identities

For one pair write `a=h_i`, `b=h_j`, `s=u_i dot u_j`, `D=1-s^2`,
`q=q_ij`, `lambda=lambda_ij`, `mu=lambda_ji`, and

\[
x=D\lambda\mu,\qquad
y=s+x=\frac{ab}{q^2},\qquad
\delta=\frac{1-s}{2}-x=\frac{1+s}{2}-y.
\]

The dual norm identity gives `0<=delta<=(1+s)/2`. Indeed,
`lambda^2+mu^2+2s lambda mu=1` implies
`x<=(1-s)/2`, while `ab>=0` gives the other endpoint. The pair
derivatives needed below are

\[
q_s=-q\lambda\mu,\qquad
q_{ss}=q\left(\frac{1-4s\lambda\mu}{D}-(\lambda\mu)^2\right),
\]

\[
q_{aa}=\frac{b^2}{Dq^3},\quad
q_{ab}=-\frac{ab}{Dq^3},\quad
q_{bb}=\frac{a^2}{Dq^3},\quad
q_{as}=\lambda^2\mu-\frac{\mu-s\lambda}{D},
\]

with `q_bs` obtained by swapping `a,lambda` with `b,mu`, and
`a q_as+b q_bs=q_s` by homogeneity.

Summing over the three orthonormal directions gives

\[
\sum_v (s')^2=2(1-s)D,\quad
\sum_v s''=2(1-s)^2,\quad
\sum_v h_i's'=p_i h_iD,
\]

\[
\sum_v(h_i')^2=p_i^2h_i^2,\quad
\sum_v h_i'h_j'=p_ip_jh_ih_js,\quad
\sum_v h_i''=p_i(p_i+1)h_i.
\]

The terms linear in the height second derivatives cancel in
`Q-kappa H`: their coefficient at index `i` is
`p_i(p_i+1)h_i(sum_j lambda_ij-kappa)`, which vanishes either by
height stationarity or because `h_i=0`.

### A common exponent cannot help when `p<=2`

When all exponents equal `p`, the remaining contribution from one pair
is

\[
T_{ij}(p)=
2(1-s)((1-s)+p(1+s))q_s
-2p^2ab(1-s)q_{ab}+2(1-s)Dq_{ss}
\]

\[
=\frac{2q}{1+s}
\left[p^2(s+x)^2-px(1+s)+D-(1+3s)x-x^2\right].
\tag{10}
\]

The bracket has the exact factorization

\[
\frac{[p(1+s)-(1-s)]^2}{4}
+(p+1)\delta\big[(2-p)(1+s)+(p-1)\delta\big].
\tag{11}
\]

For `1<=p<=2` both terms are nonnegative. For `-1<=p<=1`, the
last bracket is at least `(3-p)(1+s)/2`, using
`delta<=(1+s)/2`. For `p<-1`, use (10): its quadratic coefficient,
the coefficient of `-p`, and its constant term are nonnegative; the
last assertion is already the case `p=0` of (11). Thus

\[
\boxed{T_{ij}(p)\ge0\quad\text{for every common exponent }p\le2.}
\tag{12}
\]

For equal heights, `delta=0`, so the pair trace is nonnegative for
every real exponent. Unequal heights allow negative pair contributions
when `p>2`: for `a=1/4`, `b=1`, `s=-1/2`, one has
`q=sqrt(7)/2`, `x=9/14`, and `T_ij(3)=-12sqrt(7)/49<0`.
This example is a single active pair, not a stationary quadruple.

### Optimizing the common exponent

Set

\[
\mathcal A=\sum_{i<j}\frac{2h_i^2h_j^2}{q_{ij}^3(1+s_{ij})}>0,
\qquad
\mathcal B=2\sum_{i<j}q_{ij}x_{ij},\qquad
\mathcal C=T(0).
\]

Then `T(p)=A p^2-B p+C`, with the calligraphic letters understood.
Writing `T_2=T(2)`, equation (9) gives

\[
T_2=\sum_{i<j}\frac{q_{ij}}{1+s_{ij}}
\left[6\delta_{ij}^2+\frac{(3s_{ij}+1)^2}{2}\right]\ge0,
\]

and completing the square around `p=2` yields

\[
T(p)=T_2+(p-2)(4\mathcal A-\mathcal B)
                  +\mathcal A(p-2)^2.
\]

By (12), a negative common-exponent trace is possible only if
`B>4A`. In that case its minimum occurs at `p=B/(2A)>2`.
Consequently every local minimum satisfies the exact necessary condition

\[
\boxed{(\mathcal B-4\mathcal A)_+^2\le4\mathcal A T_2,}
\tag{13}
\]

where `z_+=max(z,0)`. Equivalently, optimization over all real `p`
gives `B^2<=4AC`; (12) makes this automatic when `B<=4A`.
Normal stationarity simplifies one coefficient further. Define
`M=sum_i alpha_i u_i u_i^T`; then `tr M=1`, and (3) gives

\[
\mathcal B=2\tau\sum_{i<j}\alpha_i\alpha_j(1-s_{ij}^2)
           =\tau(1-\operatorname{tr}(M^2)).
\tag{14}
\]

The second equality follows by expanding
`tr(M^2)=sum_{i,j}alpha_i alpha_j s_ij^2` and `sum alpha_i=1`.

### Independent exponents and a matrix condition

For all pairs put

\[
c_{ij}=\frac{h_i^2h_j^2}{(1-s_{ij}^2)q_{ij}^3},\quad
L_{ii}=\sum_{j\ne i}c_{ij},\quad
L_{ij}=-s_{ij}c_{ij}\ (i\ne j),
\]

\[
b_i=\sum_{j\ne i}(1-s_{ij}^2)h_iq_{h_i s_{ij}}.
\]

The same chain rule now gives the full trace quadratic

\[
\boxed{T(p_1,\ldots,p_4)=p^{\mathsf T}Lp+2b^{\mathsf T}p+\mathcal C.}
\tag{15}
\]

In particular,

\[
p^{\mathsf T}Lp=
\sum_{i<j}c_{ij}\|p_i u_i-p_j u_j\|^2.
\]

A zero-height coordinate has zero row and column in `L` and zero entry
in `b`; discard such coordinates. On the remaining coordinates `L` is
positive definite: there are at least three positive heights here,
every corresponding `c_ij` is positive, and no two normals are parallel.
Minimizing (15) therefore gives the stronger necessary condition

\[
\boxed{\mathcal C\ge b^{\mathsf T}L^{-1}b,}
\tag{16}
\]

equivalently the block matrix with rows `(L,b)` and
`(b^T,C)` is positive semidefinite. The common-exponent test is its
restriction to `p=p 1`, since `A=1^T L1` and `B=-2b^T1`.

Equations (13) and (16) are exact local obstructions, not a proof of
the optimal bound. No argument here shows that a full-rank stationary
configuration with `kappa<5/2` violates either condition. The one-sided
height condition at a zero coordinate also remains necessary and is
not replaced by these variations. Thus the critical classification
identified in Section 6 remains unresolved.
