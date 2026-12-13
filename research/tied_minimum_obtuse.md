# A sharp reciprocal bound for an obtuse basis with tied minimum weights

Research proof, 2026-12-13. This note proves a complete additional
all-height `5/2` region. It does not close the unrestricted inequality.
No numerical output is a premise, and no Lean compiler, elaborator,
Lake build, tests, or CI were run.

## 1. The theorem

Let four unit vectors `u_i` span `R^3` and have a strictly positive
balancing relation

\[
\sum_{i=1}^4\alpha_i u_i=0,\qquad
\alpha_i>0,\qquad\sum_i\alpha_i=1.
\]

Assume that every pair is obtuse or right,

\[
u_i\cdot u_j\le0\qquad(i\ne j),
\tag{1}
\]

and that the minimum balancing coefficient is attained at least twice.
For the three opposite-pair norms put

\[
d_1=\|\alpha_1u_1+\alpha_2u_2\|,
\quad d_2=\|\alpha_1u_1+\alpha_3u_3\|,
\quad d_3=\|\alpha_1u_1+\alpha_4u_4\|.
\]

These are positive: a vanishing pair sum and the balance would split
the four normals into two antipodal pairs, contradicting full rank.

**Theorem.** Under these hypotheses,

\[
\boxed{R={1\over d_1}+{1\over d_2}+{1\over d_3}
\ge {3(3+\sqrt3)\over\sqrt2}>10.}
\tag{2}
\]

The first constant is sharp within this class. In particular the
[reciprocal-cut theorem](reciprocal_cut_reduction.md) proves

\[
\sum_{i<j}q_{ij}\ge {5\over2}\sum_i h_i
\tag{3}
\]

for every nonnegative height vector. No symmetry of the heights is
assumed. Thus a remaining all-obtuse configuration with `R<=10` must
have a **unique** smallest balancing coefficient.

## 2. Reduction to four unnormalized lengths

Relabel the two minimum coefficients first and divide all balancing
coefficients by their common minimum. The resulting weights are

\[
a=b=1\le c\le d,
\qquad
u_1+u_2+c u_3+d u_4=0.
\]

Write `w_1=u_1`, `w_2=u_2`, `w_3=c u_3`, and `w_4=d u_4`, so their
lengths are `1,1,c,d` and their sum is zero. Put

\[
S=2+c+d,\qquad q=c^2+d^2\ge2,
\]

\[
x=\|w_1+w_2\|,\qquad
y=\|w_1+w_3\|,\qquad
z=\|w_1+w_4\|.
\]

Normalizing the weights divides all three pair norms by `S`. Hence

\[
R=(2+c+d)\left({1\over x}+{1\over y}+{1\over z}\right).
\tag{4}
\]

The obtuse hypothesis supplies two particularly useful bounds:

\[
x^2=\|w_1+w_2\|^2\le2,
\tag{5}
\]

and, since `w_4=-(w_1+w_2+w_3)` and all three cross products in the
last sum are nonpositive,

\[
d^2\le1+1+c^2,
\qquad\text{so}\qquad 0\le d^2-c^2\le2.
\tag{6}
\]

The exact opposite-pair identity is

\[
x^2+y^2+z^2=1+1+c^2+d^2=q+2.
\tag{7}
\]

For example, expanding the three squares containing `w_1` gives
`3||w_1||^2+sum_(j!=1)||w_j||^2+2w_1 dot sum_(j!=1)w_j`, which is
`sum_i||w_i||^2` because the four vectors sum to zero.

The rest of the proof uses only (5)--(7), `c>=1`, and `d>=c`.

## 3. The range `2<=q<=4`

For fixed `q=c^2+d^2`, the quantity `c+d` is minimized by the largest
allowed difference of the two squared lengths. Here `c>=1` gives
`d^2-c^2=q-2c^2<=q-2`. Therefore

\[
(c+d)^2=q+\sqrt{q^2-(d^2-c^2)^2}
\ge q+\sqrt{q^2-(q-2)^2}
=(1+\sqrt{q-1})^2.
\]

Thus `2+c+d>=3+sqrt(q-1)`.

Two applications of Cauchy--Schwarz to (7) give

\[
{1\over x}+{1\over y}+{1\over z}
\ge {9\over x+y+z}
\ge {3\sqrt3\over\sqrt{q+2}}.
\]

Consequently

\[
R\ge {3\sqrt3(3+\sqrt{q-1})\over\sqrt{q+2}}.
\tag{8}
\]

To minimize the right side, set `t=sqrt(q-1)`, so `1<=t<=sqrt(3)`.
The nonconstant factor is `(3+t)/sqrt(3+t^2)`, whose derivative is

\[
{3(1-t)\over(3+t^2)^{3/2}}\le0.
\]

Its minimum is therefore at `q=4`, where (8) becomes
`3(3+sqrt(3))/sqrt(2)`.

## 4. The reciprocal minimum when `q>=4`

For a fixed `x`, equation (7) gives `y^2+z^2=q+2-x^2`. The same
Cauchy--Schwarz argument with two variables yields

\[
{1\over y}+{1\over z}
\ge {2\sqrt2\over\sqrt{q+2-x^2}},
\tag{9}
\]

with equality exactly when `y=z`. Consider

\[
f_q(x)={1\over x}+{2\sqrt2\over\sqrt{q+2-x^2}},
\qquad 0<x\le\sqrt2.
\]

Its derivative is

\[
f_q'(x)=-{1\over x^2}
 +{2\sqrt2\,x\over(q+2-x^2)^{3/2}}.
\]

All quantities being compared are nonnegative, the condition
`f_q'(x)<=0` is equivalent to

\[
2\sqrt2\,x^3\le(q+2-x^2)^{3/2},
\quad\text{equivalently}\quad
3x^2\le q+2.
\]

This holds throughout the interval: `3x^2<=6<=q+2`. Thus the exact
minimum of the reciprocal sum under (5) and (7) occurs at

\[
x^2=2,\qquad y^2=z^2=q/2,
\]

and in particular

\[
{1\over x}+{1\over y}+{1\over z}
\ge {1\over\sqrt2}+{2\sqrt2\over\sqrt q}.
\tag{10}
\]

The cap `x^2<=2` is essential in this minimization. For `q>4`, the
unconstrained equal-square minimizer would have `x^2=(q+2)/3>2`.

Next (6) gives

\[
(c+d)^2=q+\sqrt{q^2-(d^2-c^2)^2}
\ge q+\sqrt{q^2-4}
=\left(\sqrt{{q-2\over2}}+\sqrt{{q+2\over2}}\right)^2.
\]

The extremal choices `c^2=(q-2)/2`, `d^2=(q+2)/2` obey `c>=1` when
`q>=4`. Equations (4) and (10) therefore reduce the desired bound to

\[
R\ge F(q):=
\left(2+\sqrt{{q-2\over2}}+\sqrt{{q+2\over2}}\right)
\left({1\over\sqrt2}+{2\sqrt2\over\sqrt q}\right).
\tag{11}
\]

## 5. The exact univariate minimum

**Lemma.** For every `q>=4`,

\[
F(q)\ge F(4)={3(3+\sqrt3)\over\sqrt2},
\]

with equality only at `q=4`.

**Proof.** Set `t=q/2-1>=1` and write

\[
G(t)=F(2t+2)
=(2+\sqrt t+\sqrt{t+2})
 \left({1\over\sqrt2}+{2\over\sqrt{t+1}}\right).
\]

Put `A=(t+1)^(3/2)/sqrt(2)`. Ordinary differentiation, followed by
collecting the two square-root terms, gives

\[
2(t+1)^{3/2}G'(t)=N(t)
:={A+2\over\sqrt t}+{A-2\over\sqrt{t+2}}-4.
\tag{12}
\]

One has `N(1)=0`. A second differentiation gives

\[
2N'(t)=
\sqrt{{t+1\over2}}
\left({2t-1\over t^{3/2}}+{2t+5\over(t+2)^{3/2}}\right)
-{2\over t^{3/2}}+{2\over(t+2)^{3/2}}.
\]

For `t>=1`, both terms in parentheses are positive and
`sqrt((t+1)/2)>=1`. Hence

\[
2N'(t)\ge
{2t-3\over t^{3/2}}+{2t+7\over(t+2)^{3/2}}>0.
\tag{13}
\]

The strict last inequality follows from two elementary cases. If
`t>=3/2`, its first summand is nonnegative and its second is positive.
If `1<=t<=3/2`, its first summand is at least `-1`, whereas

\[
{2t+7\over(t+2)^{3/2}}
={2\over\sqrt{t+2}}+{3\over(t+2)^{3/2}}>1,
\]

because `t+2<=7/2<4`. This proves (13).

Thus `N` is strictly increasing from `N(1)=0`. Equation (12) implies
`G'(t)>0` for `t>1`, so its unique minimum on `t>=1` is at `t=1`.
This is precisely the asserted minimum of `F` at `q=4`. Finally,

\[
F(4)=(3+\sqrt3)\left({1\over\sqrt2}+\sqrt2\right)
={3(3+\sqrt3)\over\sqrt2}.
\qquad\square
\]

Combining Sections 3--5 proves the first inequality in (2). Its strict
comparison with ten is exact:

\[
\left({3(3+\sqrt3)\over\sqrt2}\right)^2
=54+27\sqrt3>100,
\]

since `27sqrt(3)>46`, whose squared comparison is
`2187>2116`.

## 6. Sharpness and the scope of the new region

Take

\[
u_1=e_1,\qquad u_2=e_2,\qquad u_3=e_3,\qquad
u_4=-{e_1+e_2+e_3\over\sqrt3},
\]

with balancing weights proportional to `(1,1,1,sqrt(3))`. Every pair
inner product is nonpositive, the normals span `R^3`, and their minimum
weight is attained three times. All three unnormalized opposite-pair
norms are `sqrt(2)`. Therefore

\[
R={3(3+\sqrt3)\over\sqrt2},
\]

which proves sharpness of the reciprocal bound.

The equality steps also identify this configuration up to relabeling and
an orthogonal transformation. Equality forces `q=4`, then `c=1,d=sqrt(3)`
and `x^2=y^2=z^2=2`. Opposite-pair equality makes the three unit weighted
vectors `w_1,w_2,w_3` pairwise orthogonal, and `w_4` is their negative sum.

This is a sharp result about the reciprocal quantity `R` on the stated
normal class. It is not a claim that the edge--face ratio equals `5/2`
there. The all-height inequality (3) follows from the previously proved
`R>=10` theorem, and gives a complete additional geometric subcase.
The unrestricted problem, including all-obtuse positive bases with a
unique smallest weight, remains unresolved by this note.
