# Sharp height comparability in the normalized scalar baseline

Research note, 2026-12-13. This note proves an exact consequence of the
normalized scalar baseline from
[`support_three_scalar_exclusion.md`](support_three_scalar_exclusion.md).
It does not prove the remaining three-positive-height stationary case or
the unrestricted `5/2` inequality. No compilation, elaboration, build,
test, or CI was run.

## 1. Statement

Suppose

\[
r_i>0,\qquad \sum_{i=1}^3r_i=\kappa,\qquad
\frac94\le\kappa\le\frac52,\qquad r_i\le\frac53,
\qquad x_i=\sqrt{1+r_i^2}.
\]

Let `h_i>0` satisfy the baseline

\[
\sum_i x_i h_i+\sum_{i<j}\max(h_i,h_j)
\le\kappa\sum_i h_i.
\tag{1}
\]

Then

\[
\boxed{\frac{\max_i h_i}{\min_i h_i}
\le 15-2\sqrt{34}<\frac{27}{8}.}
\tag{2}
\]

The first inequality is strict if every `r_i<5/3`. The constant
`15-2sqrt(34)` is sharp for (1) on the displayed closed radius domain.
No transverse-triangle or comparison-matrix condition is needed for
this result.

In the scalar reduction, the variables here are `h_i=g_i`, or any common
positive multiple of the `g_i`. Thus the conclusion applies after the
common-radius contraction and the existing exclusion of a normalized
radius at least `5/3`. It is not a height-ratio assertion about the
uncontracted geometric stationary tuple.

## 2. Reduction to two endpoint height patterns

Write

\[
K_*=15-2\sqrt{34},\qquad t_* = \frac1{K_*}.
\]

The elementary comparisons

\[
\sqrt{34}<\frac{35}{6},\qquad 16\sqrt{34}>93
\]

follow respectively from `1224<1225` and `8704>8649`. Consequently

\[
\frac{10}{3}<K_*<\frac{27}{8},\qquad
0<t_*<\frac3{10}.
\tag{3}
\]

Relabel the heights in descending order and divide them by their maximum:

\[
(h_1,h_2,h_3)=(1,u,t),\qquad 0<t\le u\le1.
\]

The associated radii are relabeled with them; no ordering of the radii
is assumed. The baseline becomes

\[
E(u,t):=x_1+2-\kappa
       +u(x_2+1-\kappa)+t(x_3-\kappa)\le0.
\tag{4}
\]

For fixed `t`, this is affine in `u`. Therefore it is enough to compare
the two endpoint values

\[
E(t,t)=x_1+t(x_2+x_3)+2+t-\kappa(1+2t),
\tag{5}
\]

\[
E(1,t)=x_1+x_2+3-2\kappa+t(x_3-\kappa).
\tag{6}
\]

We show that both endpoints are positive if `t<t_*`. They are also
positive when `t=t_*` and every radius is strictly below `5/3`.

## 3. The two equal smaller heights

The triangle inequality in `R^2`, applied to the vectors `(1,r_i)`
with coefficients `1,t,t`, gives

\[
x_1+t(x_2+x_3)
\ge
\sqrt{(1+2t)^2+
       \big(r_1+t(r_2+r_3)\big)^2}.
\]

If `0<t<=t_*`, then `t<1` and

\[
r_1+t(r_2+r_3)=t\kappa+(1-t)r_1
\ge\frac94t.
\]

Using `kappa<=5/2` in (5), we obtain

\[
E(t,t)\ge
\sqrt{(1+2t)^2+\frac{81}{16}t^2}
-\left(\frac12+4t\right)>0.
\tag{7}
\]

The strict comparison follows by squaring two nonnegative quantities.
Its exact remainder is

\[
(1+2t)^2+\frac{81}{16}t^2
-\left(\frac12+4t\right)^2
=\frac34-\frac{111}{16}t^2
>\frac34-\frac{111}{16}\left(\frac3{10}\right)^2
=\frac{201}{1600}>0.
\]

## 4. The two equal larger heights

The radius bound gives

\[
x_3\le\frac{\sqrt{34}}3<\frac94\le\kappa.
\tag{8}
\]

Thus replacing `t<=t_*` by `t_*` in the final term of (6) gives a lower
bound, strictly smaller when `t<t_*`. Set `R=r_3`. Another application
of the triangle inequality to `(1,r_1)` and `(1,r_2)` yields

\[
x_1+x_2\ge\sqrt{4+(\kappa-R)^2}.
\]

It follows that

\[
E(1,t)\ge \Phi(\kappa,R),
\]

where

\[
\Phi(\kappa,R)
=\sqrt{4+(\kappa-R)^2}
 +t_*\sqrt{1+R^2}+3-(2+t_*)\kappa.
\tag{9}
\]

For fixed `R`, this function decreases strictly with `kappa`, since

\[
\frac{\partial\Phi}{\partial\kappa}
=\frac{\kappa-R}{\sqrt{4+(\kappa-R)^2}}-(2+t_*)<0.
\]

Therefore

\[
\Phi(\kappa,R)\ge\Phi(5/2,R).
\]

The last function also decreases strictly for `0<=R<=5/3`. Indeed,
`5/2-R>=5/6`, the function `z/sqrt(4+z^2)` is increasing for
`z>=0`, and (3) gives

\[
\frac{d}{dR}\Phi(5/2,R)
=-\frac{5/2-R}{\sqrt{4+(5/2-R)^2}}
  +t_*\frac{R}{\sqrt{1+R^2}}
\le-\frac5{13}+t_*
<-\frac5{13}+\frac3{10}<0.
\]

At the endpoint the value is exactly zero:

\[
\begin{aligned}
\Phi\left(\frac52,\frac53\right)
&=\frac{13}{6}+t_*\frac{\sqrt{34}}3
  +3-\left(2+t_*\right)\frac52\\
&=\frac16-t_*\frac{15-2\sqrt{34}}6=0.
\end{aligned}
\tag{10}
\]

Consequently `E(1,t)>0` whenever `t<t_*`: the replacement of `t` by
`t_*` was then strict. Also `E(1,t_*)>0` when `R<5/3`, by the strict
decrease in `R` above.

Together with (7), affine interpolation in `u` contradicts (4) if
`t<t_*`. If all radii are strictly below `5/3`, the same contradiction
holds for `t=t_*`. This proves (2) and its strict version.

For the rational corollary alone, one may instead run the same argument
with `t_0=8/27`. The endpoint in (10) is then the explicit positive
number

\[
\frac{16\sqrt{34}-93}{162}>0.
\]

## 5. Sharpness for the baseline alone

Take

\[
\kappa=\frac52,\qquad
(r_1,r_2,r_3)=\left(\frac53,\frac5{12},\frac5{12}\right),
\qquad
(h_1,h_2,h_3)=(t_*,1,1).
\]

Then

\[
(x_1,x_2,x_3)
=\left(\frac{\sqrt{34}}3,\frac{13}{12},\frac{13}{12}\right).
\]

The left side of (1) minus its right side is

\[
t_*\left(\frac{\sqrt{34}}3-\frac52\right)
 +\frac{13}{6}+3-5
=\frac16-t_*\frac{K_*}{6}=0.
\]

Its height ratio is exactly `K_*`, establishing sharpness on the closed
radius domain. This example is only a baseline example: it does not
satisfy the transverse-triangle condition. In fact

\[
h_1r_1x_1=t_*\frac{5\sqrt{34}}9
>\frac{65}{72}
=h_2r_2x_2+h_3r_3x_3.
\]

Multiplying this comparison by the positive number `72K_*`
gives the equivalent inequality

\[
40\sqrt{34}>65(15-2\sqrt{34}),
\quad\text{that is}\quad 34\sqrt{34}>195.
\]

This is true because `34^3=39304>38025=195^2`. Hence the sharp baseline
example does not supply a tuple for the remaining stationary problem.

## 6. The remaining bounded-height implication is open

The result replaces the normalized scalar baseline by a useful necessary
height-comparability constraint. It does not show that the following
system is inconsistent:

\[
\frac94\le\kappa\le\frac52,\qquad
\sum_i r_i=\kappa,\qquad 0<r_i<\frac53,
\]

\[
\frac{\max_i h_i}{\min_i h_i}<15-2\sqrt{34},
\qquad
h_i r_i\sqrt{1+r_i^2}
\le\sum_{j\ne i}h_j r_j\sqrt{1+r_j^2},
\]

\[
w_i=\frac{h_i r_i^2\sqrt{1+r_i^2}}
           {\sum_j h_j r_j^2\sqrt{1+r_j^2}},
\qquad
2\sum_i w_i^2+\kappa\sum_i\frac{w_i}{(1+r_i^2)^{3/2}}\ge2.
\]

Proving that inconsistency would close the weak scalar necessary-condition
route for the three-positive-height stationary case. No symmetry
reduction or global maximization claim for this system is asserted here.
The proof of (2) uses only the explicit analytic inequalities above;
it has no numerical-search or optimizer premise.
