# Independent normal variations and squared-balance coordinates

Research note, 2026-12-13. This note gives additional exact necessary
conditions for a full-rank, four-positive-height local minimum of the
two-halfspace problem. It also rules out two natural translation traces
as descent arguments. **It does not prove the unrestricted `5/2`
inequality or classify all critical points.**

The arguments below are analytic. No numerical output is a premise, and
no Lean compiler, elaborator, Lake build, tests, or CI were run.

## 1. The stationary setting

Use the notation of [`global_halfspace_closure.md`](global_halfspace_closure.md).
The four unit normals span `R^3` and have a positive balance

\[
\sum_i\alpha_i u_i=0,\qquad \alpha_i>0.
\]

All four heights are positive. Put `H=sum h_i`, `Q=sum q_ij`, and
`kappa=Q/H`. At a full stationary point every pair is strictly active.
For a pair write

\[
a=h_i,\quad b=h_j,\quad s=u_i\cdot u_j,\quad D=1-s^2,
\quad q=q_{ij},\quad \lambda=\lambda_{ij},\quad\mu=\lambda_{ji}.
\]

Thus `-1<s<1`, `D>0`, and

\[
q^2={a^2+b^2-2sab\over D},\qquad
\lambda={a-sb\over Dq},\qquad
\mu={b-sa\over Dq}.
\]

The first-order equations already proved in that note are

\[
q_{ij}\lambda_{ij}\lambda_{ji}=\tau\alpha_i\alpha_j,
\qquad \tau>0,\qquad
\sum_{j\ne i}\lambda_{ij}=\kappa,
\tag{1}
\]

and

\[
\sum_{j\ne i}q_{ij}\lambda_{ij}^{2}
=\kappa h_i+\tau\alpha_i^2.
\tag{2}
\]

The normalization of `alpha` is immaterial here: rescaling it changes
`tau` accordingly. All second variations concern `F=Q-kappa H`. A local
minimum of `Q/H` is also a local minimum of `F`, because `H>0`.

## 2. Independent normal speeds give a matrix obstruction

Choose arbitrary real vectors `c=(c_i)` and `d=(d_i)`. For each fixed
ambient vector `v`, use the admissible path

\[
u_i(t)={u_i+t c_i v\over\|u_i+t c_i v\|},\qquad
h_i(t)=h_i\exp\bigl(t d_i(u_i\cdot v)\bigr).
\tag{3}
\]

The positive-enclosure, full-rank, positive-height, and strict-activity
conditions persist for sufficiently small `t`. Sum the second derivative
of `F` over three orthonormal choices of `v`.

For one pair, direct differentiation of (3) gives

\[
\sum_v(s')^2=D(c_i^2+c_j^2-2s c_i c_j),
\]

\[
\sum_v s''=-2s(c_i^2+c_j^2)+2(1+s^2)c_i c_j,
\]

\[
\sum_v h_i's'=d_i h_i c_jD,\qquad
\sum_v(h_i')^2=d_i^2h_i^2,\qquad
\sum_vh_i'h_j'=d_id_jh_ih_js.
\tag{4}
\]

For example,
`s'=[c_i(u_j-su_i)+c_j(u_i-su_j)] dot v`, from which the first and
third identities follow. The terms involving `h_i''` cancel globally:
their coefficient in `F''` is `sum_j lambda_ij-kappa=0`.

The required pair derivatives are

\[
q_s=-q\lambda\mu,\qquad
q_{ss}=q\left({1-4s\lambda\mu\over D}-(\lambda\mu)^2\right),
\]

\[
q_{aa}={b^2\over Dq^3},\qquad
q_{ab}=-{ab\over Dq^3},\qquad
q_{bb}={a^2\over Dq^3},
\]

\[
q_{as}=\lambda^2\mu-{\mu-s\lambda\over D},\qquad
q_{bs}=\mu^2\lambda-{\lambda-s\mu\over D}.
\tag{5}
\]

Set

\[
\gamma_{ij}={h_i^2h_j^2\over D_{ij}q_{ij}^3}>0.
\]

Define four-by-four real matrices `A,B,L` as follows. The matrices `A`
and `L` are symmetric; `B` need not be.

\[
A_{ii}=\sum_{j\ne i}(D_{ij}q_{ss}-2s_{ij}q_s),
\qquad
A_{ij}=-s_{ij}D_{ij}q_{ss}+(1+s_{ij}^2)q_s\quad(i\ne j),
\]

\[
B_{ii}=0,\qquad
B_{ij}=D_{ij}h_iq_{h_i s_{ij}}\quad(i\ne j),
\]

\[
L_{ii}=\sum_{j\ne i}\gamma_{ij},\qquad
L_{ij}=-s_{ij}\gamma_{ij}\quad(i\ne j).
\tag{6}
\]

All pair derivatives on the right are evaluated at that pair's current
data. Equations (4)--(5) give the exact trace

\[
\boxed{T(c,d)=c^{\mathsf T}Ac+2d^{\mathsf T}Bc+d^{\mathsf T}Ld.}
\tag{7}
\]

Consequently every local minimum in this stratum satisfies

\[
\boxed{\begin{pmatrix}A&B^{\mathsf T}\\B&L\end{pmatrix}\succeq0.}
\tag{8}
\]

The height block is positive definite. Indeed

\[
d^{\mathsf T}Ld
=\sum_{i<j}\gamma_{ij}\|d_i u_i-d_j u_j\|^2.
\]

If this vanishes, every displayed vector vanishes. No two normals are
parallel in a full positive basis, so this forces all `d_i=0`.
Completing the square in (7) proves the equivalent four-by-four condition

\[
\boxed{A-B^{\mathsf T}L^{-1}B\succeq0.}
\tag{9}
\]

The independent-exponent test in Section 8 of
[`global_halfspace_closure.md`](global_halfspace_closure.md) is the
restriction `c=(1,1,1,1)`. In its notation,
`C=1^T A1` and `b=B1`, so its scalar Schur-complement condition is
`1^T(A-B^T L^{-1}B)1>=0`. Condition (9) requires nonnegativity for every
`c`, not just this one vector. No argument here shows that a stationary
configuration of value less than `5/2` violates (9).

### Check at the regular point

Normalize the regular heights to `h_i=1/4`. Then
`s_ij=-1/3`, `q_ij=sqrt(3)/4`, and
`lambda_ij=sqrt(3)/2`. Formula (6) gives

\[
A_{ii}={3\sqrt3\over4},\quad A_{ij}=-{\sqrt3\over12},\quad
B_{ii}=0,\quad B_{ij}=-{\sqrt3\over12},
\]

\[
L_{ii}={3\sqrt3\over32},\qquad L_{ij}={\sqrt3\over96}\quad(i\ne j).
\]

If `J` is the all-ones matrix, their Schur complement is

\[
A-B^{\mathsf T}L^{-1}B={3\sqrt3\over16}(4I-J).
\tag{10}
\]

It is positive semidefinite with kernel spanned by the all-ones vector.
For that normal speed the minimizing height speed is `d=2c`. Thus the
larger quadratic test retains the known regular null direction; a
higher variation is required there.

## 3. Two natural translations have nonnegative traces

### Translation of the points `h_i u_i`

Translate all four points `h_i u_i` by the same vector. At first order
this is the choice `c_i=d_i=1/h_i` in (3). The actual translated heights
have different second derivatives from the exponential path, but the
difference cancels in `F''` by (1).

For a pair put `N=a^2+b^2-2sab=Dq^2`. Substitution in (4)--(5), followed
by collecting terms, gives its contribution to the stationary trace:

\[
T_{ij}={q\over a^2b^2DN}
\left[(a-b)^2\bigl((a+b)^2-4ab s^3\bigr)
      +4a^2b^2s^2(1-s)^2\right]\ge0.
\tag{11}
\]

Every denominator is positive, and
`(a+b)^2-4ab s^3>=(a+b)^2-4ab=(a-b)^2`. This proves the sign directly,
without a numerical calculation. Equality in (11) requires `a=b` and
`s=0`. Four unit vectors in `R^3` cannot be pairwise orthogonal, so the
sum of (11) is strictly positive in the present stratum.

For a separate check, the pair Laplacian before the height cancellation
is

\[
\Delta q={q(a^2+b^2-2ab s^3)\over a^2b^2D}.
\]

Subtracting `2lambda/a+2mu/b` from this pair expression gives (11).
The summed subtraction equals `2kappa sum_i(1/h_i)`, exactly the
Laplacian of `kappa H` under this translation.

### Translation of the polar vertices `u_i/h_i`

Let `X_i=u_i/h_i`. The exact reciprocal-distance identity in
[`paired_weight_five_halves.md`](paired_weight_five_halves.md) is

\[
q_{ij}=1/\operatorname{dist}(0,[X_i,X_j]),\qquad
h_i=1/\|X_i\|.
\]

At a strictly active pair the nearest point is in the relative interior
of the polar segment, and remains there under sufficiently small common
translations. Locally its distance is the distance to a fixed-direction
line. Its reciprocal depends on two transverse coordinates, and the
ordinary two-dimensional calculation
`Delta(1/r)=1/r^3` gives `Delta q_ij=q_ij^3`. Meanwhile `1/||X_i||` is
harmonic in three dimensions away from zero. Hence the common-translation
trace is

\[
\Delta(Q-\kappa H)=\sum_{i<j}q_{ij}^3>0.
\tag{12}
\]

In the variables of (3), this translation has first-order speeds
`c_i=h_i`, `d_i=-h_i`. Neither translation supplies a negative-trace
argument against an interior minimum.

## 4. A scalar chart for the full normal stratum

There is an exact coordinate description useful for further variation
arguments. Put

\[
x_i=\alpha_i^2>0,\qquad
D_1=d_{12}^2=d_{34}^2,\quad
D_2=d_{13}^2=d_{24}^2,\quad
D_3=d_{14}^2=d_{23}^2.
\]

For a pair let `D_ij` denote its corresponding `D_r`. The Gram matrix of
the weighted normals `w_i=alpha_i u_i` is

\[
W_{ii}=x_i,\qquad
W_{ij}={D_{ij}-x_i-x_j\over2}\quad(i\ne j).
\tag{13}
\]

Every row sum of this matrix equals

\[
{D_1+D_2+D_3-(x_1+x_2+x_3+x_4)\over2}.
\]

Therefore the balance identity is equivalent to the single scalar
equation

\[
\boxed{D_1+D_2+D_3=x_1+x_2+x_3+x_4.}
\tag{14}
\]

The remaining realizability condition is essential: `W` must be positive
definite on the three-dimensional subspace perpendicular to the all-ones
vector. Under (14), this is equivalent to `W` being positive semidefinite
of rank three. Such a matrix has a Gram realization by vectors `w_i` in
`R^3`; its row sums imply `sum w_i=0`. Their normalized vectors
`u_i=w_i/sqrt(x_i)` give the required full positive basis.

Positive definiteness on that fixed subspace is an open condition.
Thus sufficiently small variations of these seven scalars satisfying
(14) are genuine variations of the normal geometry. Common positive
scaling of all `x_i,D_r` changes only the scale of the balancing weights,
so the chart has the expected five normal shape parameters. Equation
(14) alone, without positivity of `W`, does not characterize Euclidean
normal configurations and must not be used as such a relaxation.

### Fixing the opposite-pair norms and weighted heights

Fix the three `D_r` and the four positive numbers

\[
z_i=\alpha_i h_i.
\]

Allow `x_i` to vary subject to (14), and set `h_i=z_i/sqrt(x_i)`.
This gives a three-dimensional family of admissible local variations.
For a pair, with `c=(D_ij-x_i-x_j)/2`, its distance is explicitly

\[
q_{ij}^2=
{x_jz_i^2+x_iz_j^2+(x_i+x_j-D_{ij})z_iz_j
 \over x_ix_j-(D_{ij}-x_i-x_j)^2/4}.
\tag{15}
\]

The denominator is positive and strict activity persists locally. To
obtain (15), use the two weighted constraints `w_i dot v>=z_i` and
`w_j dot v>=z_j` and invert their two-by-two Gram matrix.

There is also a concise exact Hessian condition in this chart. Let

\[
W_{ij}^{(2)}=\begin{pmatrix}x_i&c\\c&x_j\end{pmatrix},\qquad
v_{ij}={(W_{ij}^{(2)})^{-1}(z_i,z_j)^{\mathsf T}\over q_{ij}}.
\]

These two entries of `v_ij` are
`lambda_ij/alpha_i` and `lambda_ji/alpha_j`. For a variation `x_i'=t_i`
with `sum t_i=0`, define

\[
E_{ij}=\begin{pmatrix}
t_i&-(t_i+t_j)/2\\
-(t_i+t_j)/2&t_j
\end{pmatrix}.
\]

Differentiating the inverse matrix along this affine variation gives

\[
q_{ij}''=q_{ij}\left[
 v_{ij}^{\mathsf T}E_{ij}(W_{ij}^{(2)})^{-1}E_{ij}v_{ij}
 -{(v_{ij}^{\mathsf T}E_{ij}v_{ij})^2\over4}\right].
\tag{16}
\]

Also `H''=(3/4)sum_i h_i t_i^2/x_i^2`. Every local minimum consequently
satisfies, for every `t` of zero sum,

\[
\boxed{\sum_{i<j}q_{ij}\left[
 v_{ij}^{\mathsf T}E_{ij}(W_{ij}^{(2)})^{-1}E_{ij}v_{ij}
 -{(v_{ij}^{\mathsf T}E_{ij}v_{ij})^2\over4}\right]
 \ge {3\kappa\over4}\sum_i{h_i t_i^2\over x_i^2}.}
\tag{17}
\]

For completeness, the first derivative in these coordinates is also
consistent with stationarity. Equation (1) gives
`q_ij(v_ij)_1(v_ij)_2=tau`, so

\[
\partial_{x_i}Q
=-\frac12\sum_{j\ne i}q_{ij}
       {\lambda_{ij}^2\over\alpha_i^2}+{3\tau\over2}
=\tau-{\kappa h_i\over2x_i}
\]

by (2). Since `partial_(x_i)H=-h_i/(2x_i)`, one obtains
`partial_(x_i)(Q-kappa H)=tau`, constant in `i`, as required by
`sum t_i=0`.

## 5. The complete cubic on the regular null family

The chart above identifies an explicit three-dimensional null family at
the regular point. Normalize

\[
x_i={1\over16},\qquad D_r={1\over12},\qquad
z_i={1\over16},\qquad h_i={1\over4}.
\]

Fix `D,z`, choose real `t_i` with `sum t_i=0`, and use
`x_i(epsilon)=1/16+epsilon t_i`. All configurations remain admissible for
sufficiently small `epsilon`. At zero, (16) reduces to

\[
q_{ij}''=18\sqrt3\,(t_i-t_j)^2.
\]

Since `sum_(i<j)(t_i-t_j)^2=4sum_i t_i^2`, the two sides of (17) are
equal. Thus this entire family has zero second variation, not just the
single axial path previously exhibited.

Its cubic is equally explicit. Let `q_0=sqrt(3)/4` and
`kappa_0=3sqrt(3)/2`. When `z_i=z_j=z=1/16`, put
`A=x_i+x_j`, `B=x_i-x_j`, and `D=1/12`. Equation (15) becomes

\[
q_{ij}^2={4z^2\over D-B^2/(2A-D)}.
\]

Expanding this expression and `h_i=z/sqrt(x_i)` at `epsilon=0` gives

\[
q_{ij}=q_0+9\sqrt3\,(t_i-t_j)^2\epsilon^2
 -108\sqrt3\,(t_i-t_j)^2(t_i+t_j)\epsilon^3
 +O(\epsilon^4),
\]

\[
h_i={1\over4}-2t_i\epsilon+24t_i^2\epsilon^2
 -320t_i^3\epsilon^3+O(\epsilon^4).
\]

The identity
`sum_(i<j)(t_i-t_j)^2(t_i+t_j)=4sum_i t_i^3`
holds when `sum t_i=0`. Consequently

\[
\boxed{Q-\kappa_0 H
=48\sqrt3\left(\sum_i t_i^3\right)\epsilon^3
 +O(\epsilon^4).}
\tag{18}
\]

For example `t=(1,1,1,-3)` has cubic sum `-24`; sufficiently small
positive `epsilon` gives a strict decrease in `Q/H`. The scalar Gram
chart proves directly that these are actual enclosing normal
configurations. Formula (18) is an additional explicit description of
the known regular saddle, not an exclusion of every other critical point.

## 6. What is still missing

Conditions (9) and (17) are exact additional local obstructions. The
translation identities (11)--(12) show that two plausible trace shortcuts
have the wrong sign. Formula (18) resolves the regular null family to
third order.

No argument in this note shows that an unequal-height stationary point
with `kappa<5/2` fails either matrix condition. In particular, the
remaining reciprocal-cut region `1/d_12+1/d_13+1/d_14<10` is not closed
by these calculations. The unrestricted sharp coefficient remains open.
