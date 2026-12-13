# Exact reductions for an all-obtuse star certificate

Research note, 2026-12-13. The unrestricted `5/2` inequality and the
complete all-obtuse case are **not proved in this note**. The results
below close several precise strata of a sufficient certificate. They
are analytic arguments; no numerical search, Lean compilation,
elaboration, build, test, or CI result is a premise.

## 1. The graph-Laplacian domain

Suppose four unit normals have a positive balance

\[
\sum_i\alpha_i u_i=0,\qquad \alpha_i>0,
\]

and every distinct scalar product is nonpositive. Set

\[
w_{ij}=-\alpha_i\alpha_j\langle u_i,u_j\rangle\ge0.
\]

Taking scalar products with the balance gives

\[
\alpha_i^2=\sum_{j\ne i}w_{ij}. \tag{1}
\]

Thus the Gram matrix of the balanced vectors `alpha_i u_i` is the
weighted graph Laplacian with conductances `w_ij`. Conversely, every
connected nonnegative graph on four vertices has a Laplacian of rank
three, whose Gram realization supplies such a full-rank positive basis.
Indeed its quadratic form is

\[
\sum_{i<j}w_{ij}(v_i-v_j)^2,
\]

so its kernel is exactly the constant vectors when the graph is
connected. Normalizing the four Gram vectors gives unit normals and the
positive balancing weights in (1).

Choose a smallest weight as pivot, and label the weights and opposite
pair norms by

\[
(\alpha_p,\alpha_i,\alpha_j,\alpha_k)=(a,b,c,d),
\qquad a\le b,c,d,
\]
\[
x=d_{pi}=d_{jk},\qquad y=d_{pj}=d_{ik},\qquad z=d_{pk}=d_{ij}.
\]

The exact all-obtuse scalar domain is

\[
x^2+y^2+z^2=a^2+b^2+c^2+d^2, \tag{2}
\]
\[
\begin{aligned}
x^2&\le a^2+b^2,&x^2&\le c^2+d^2,\\
y^2&\le a^2+c^2,&y^2&\le b^2+d^2,\\
z^2&\le a^2+d^2,&z^2&\le b^2+c^2.
\end{aligned} \tag{3}
\]

For example `w_pi=(a^2+b^2-x^2)/2`; the other five conductances are
given by the corresponding expressions. Equation (2) makes their row
sums equal to the squared weights. Thus (2)--(3) already give a
positive semidefinite Laplacian; a separate Gram positivity hypothesis
is unnecessary. Connectedness is still required for rank three.

The scale-invariant reciprocal sum is

\[
R=(a+b+c+d)(1/x+1/y+1/z). \tag{4}
\]

The reciprocal-cut theorem covers `R>=10`. The theorem in
[`tied_minimum_obtuse.md`](tied_minimum_obtuse.md) covers every repeated
smallest weight, since it gives

\[
R\ge\frac{3(3+\sqrt3)}{\sqrt2}>10.
\]

Consequently the remaining all-obtuse region has `R<10` and a unique
smallest weight.

## 2. A sufficient uniform-star row inequality

Use the swapped balancing certificate on the three core pairs not
containing `p`. At the distinguished core index `i` it supplies

\[
L=\frac c z+\frac d y.
\]

Put

\[
t=-\langle u_p,u_i\rangle
 =\frac{a^2+b^2-x^2}{2ab}\ge0,
\qquad
f(t)=\frac{5t+\sqrt{11+25t^2}}6. \tag{5}
\]

The star pair can supply coefficient `5/6` to the pivot and coefficient
`f(t)` to its core endpoint, since

\[
f(t)^2+\frac{25}{36}-\frac53t f(t)=1.
\]

Therefore the three row inequalities

\[
\boxed{L_i+f(t_i)\ge\frac52}\tag{6}
\]

would give coefficient `5/2` at every core index and total pivot
coefficient `3*(5/6)=5/2`. Summing the six genuine pair certificates
would prove `Q>=(5/2)H` for every nonnegative height vector.

Throughout the following arguments we use the elementary strict bound

\[
f(t)>\frac12+\frac76t\qquad(t\ge0). \tag{7}
\]

Both sides of the required root comparison are positive, and

\[
11+25t^2-(3+2t)^2
 =21(t-2/7)^2+2/7>0.
\]

The remaining sections establish particular instances of (6). They do
not assert that every scalar point satisfying (2)--(4) obeys (6).

## 3. Free-pair stationary reduction

For either objective `F=c/z+d/y+f(t)` or
`F=c/z+d/y+k t` with fixed `k>0`, the nonreciprocal term depends only
on `a,b,x`. Consider a local minimizing stratum on which `c,d,y,z`
occur in no active weight-order or pair-cap constraint. Use Fritz John
multipliers `theta>=0` on `F`, `nu>=0` on `R-10`, and `lambda` on

\[
E=x^2+y^2+z^2-a^2-b^2-c^2-d^2.
\]

Write `S=a+b+c+d` and `V=1/x+1/y+1/z`. The four free derivative
equations are

\[
\theta/z+\nu V=2\lambda c,\qquad
\theta/y+\nu V=2\lambda d,
\]
\[
\theta d+\nu S=2\lambda y^3,\qquad
\theta c+\nu S=2\lambda z^3.
\]

Subtraction gives

\[
\theta(1/z-1/y)=2\lambda(c-d),\qquad
\theta(c-d)=2\lambda(z^3-y^3).
\]

If `theta>0`, multiplication makes the two sides have opposite signs
unless `y=z`; then the equations give `c=d`. If `theta=0`, the
denominator equations either give `lambda>0` and directly `y=z,c=d`,
or force `lambda=nu=0`. In the latter case the remaining free equations
force all multipliers to vanish, which is forbidden. Thus

\[
\boxed{c=d,\qquad y=z.} \tag{8}
\]

The same conclusion holds if the only additional active cap involving
these variables is `x^2<=c^2+d^2`. Its nonnegative multiplier `zeta`
replaces `lambda` in the first difference equation by `lambda+zeta`.
The denominator equations give `lambda>=0`, so the same opposite-sign
argument applies. A simultaneous direct cap `x^2<=a^2+b^2` does not
change these four equations.

This is a local reduction. It does not exclude the other active-cap
strata by itself.

## 4. The symmetric row is always sufficient

Assume (8), and write `c=d=C`, `y=z=Y`. From (2) and (5),

\[
Y^2=C^2+ab t,\qquad
v=ab t/C^2\ge0,\qquad
L=\frac2{\sqrt{1+v}}.
\]

Set `A=a/C<=1`, `B=b/C`. The complementary cap `x^2<=2C^2` gives

\[
B^2\le2-A^2+2v.
\]

Consequently

\[
v^2=A^2B^2t^2
\le A^2(2-A^2+2v)t^2
\le(1+2v)t^2, \tag{9}
\]

where the final difference is
`(1-A^2)(1-A^2+2v)>=0`. Thus

\[
\begin{aligned}
2-L
&=\frac{2v}{1+v+\sqrt{1+v}}
\le\frac{2v}{2+v}\\
&\le\frac2{\sqrt3}\frac v{\sqrt{1+2v}}
\le\frac2{\sqrt3}t
\le\frac76t.
\end{aligned} \tag{10}
\]

The second line uses `(2+v)^2-3(1+2v)=(v-1)^2>=0`, and the last
comparison follows from `48<49`. Combining (7) and (10) proves

\[
\boxed{L+f(t)>5/2.}\tag{11}
\]

This row result does not need `R<=10`.

## 5. A pendant minimum pivot: its attached row

Suppose the minimum-weight pivot is a pendant graph vertex, and its
sole edge is to the distinguished index `i`. Scale `a=1`. Then

\[
t=1/b,\qquad c,d\ge1,\qquad b^2\le1+c^2+d^2,
\]
\[
L=\frac c{\sqrt{1+d^2}}+\frac d{\sqrt{1+c^2}}. \tag{12}
\]

Put `C=c^2+d^2>=2` and `q=cd>=1`. For fixed `C`, direct differentiation
of

\[
L^2=\frac{C+C^2-2q^2}{1+C+q^2}
       +\frac{2q}{\sqrt{1+C+q^2}}
\]

shows that its derivative in `q` has the sign of
`sqrt(1+C+q^2)-q(C+2)`, which is negative because

\[
q^2(C+2)^2-(1+C+q^2)
 =(C+1)(q^2(C+3)-1)>0.
\]

Its minimum therefore occurs at the largest permissible value `q=C/2`,
so

\[
L\ge2\sqrt{C/(C+2)}\ge\sqrt2. \tag{13}
\]

If `t<=1/sqrt(3)`, the bound on `b` gives `C>=1/t^2-1`, hence

\[
L\ge2\sqrt{\frac{1-t^2}{1+t^2}}.
\]

For `X=2t^2/(1+t^2)<=1/2`, squaring proves
`sqrt(1-X)>=1-2X/3`. Therefore

\[
2-L\le\frac{8t^2}{3(1+t^2)}
\le\frac2{\sqrt3}t\le\frac76t.
\]

Here `t/(1+t^2)<=sqrt(3)/4` on the indicated interval. If instead
`t>=1/sqrt(3)`, (13) gives

\[
L\ge\sqrt2>4/3\ge2-(2/\sqrt3)t.
\]

In both cases (7) proves (11). Thus the attached row of a pendant
minimum pivot is sufficient without any reciprocal-sum assumption.
Its two orthogonal rows are treated separately in
[`pendant_pivot_orthogonal_row.md`](pendant_pivot_orthogonal_row.md).

**Complete geometric corollary.** If a smallest-weight vertex of the
all-obtuse normal graph has degree one, then the coefficient `5/2` holds
for every nonnegative height vector. For `R>=10` this is the
reciprocal-cut theorem. For `R<=10`, the present section proves the
attached row and the cited note proves both orthogonal rows. Section 2
then assembles all six pair certificates. No stationarity or symmetry of
the heights is used.

In particular this covers every connected tree on four normal indices.
Such a tree is a star or a path. In a star every leaf's weighted degree
is smaller than the center's. In a path each inner vertex has weighted
degree larger than that of its adjacent endpoint. Hence a global minimum
weighted degree, equivalently a minimum balancing weight, occurs at a
leaf. A graph edge here means a strictly negative normal scalar product;
absent graph edges mean orthogonal normals.

## 6. A nonminimum pendant vertex, away from the distinguished row

Suppose `w_pk=w_ik=0`: the nonpivot vertex `k`, of weight `d`, is
pendant at `j`, of weight `c`. Scale the minimum weight to `a=1`.
Then `b,d>=1`, and with `t=w_pi/b` one has

\[
0\le t\le1/b,\qquad
C^2=1+b^2-2bt,\qquad c^2=C^2+d^2,
\]
\[
y^2=b^2+d^2,\qquad z^2=1+d^2,
\qquad F(t)=c/z+d/y+f(t). \tag{14}
\]

Because `C^2>=b^2-1` and `d>=1`, one has `c>=b`. Consequently

\[
F'(t)=f'(t)-\frac b{cz}
\ge\frac56-\frac1{\sqrt2}>0. \tag{15}
\]

Thus a failure `F(t)<5/2` would imply

\[
L_0(b,d):=\frac{\sqrt{1+b^2+d^2}}{\sqrt{1+d^2}}
          +\frac d{\sqrt{b^2+d^2}}
<\frac{15-\sqrt{11}}6<\frac{39}{20}. \tag{16}
\]

We first show that (16) forces `b,d<6/5`. Put `B=b^2`, `D=d^2`.
The derivative of `L_0` in `b` is positive for `b,d>=1`: after comparing
positive squares, its sign is that of

\[
(B+D)^3-D(1+D)(1+B+D).
\]

Writing `B=1+u` expands this as

\[
D+1+(D+1)(2D+3)u+3(D+1)u^2+u^3>0.
\]

When `1<=B<=2`, the derivative in `d` is also positive. Its corresponding
polynomial is

\[
\begin{aligned}
&(1+B+D)(1+D)^3-D(B+D)^3\\
&=(4-2B)D^3+(3B+6-3B^2)D^2
 +(3B+4-B^3)D+B+1>0.
\end{aligned}
\]

All coefficients are nonnegative on `1<=B<=2`; the linear coefficient
is at least two. Monotonicity therefore gives

\[
b\ge6/5\ \Longrightarrow\ L_0(b,d)\ge L_0(6/5,1)>39/20,
\]
\[
d\ge6/5\ \Longrightarrow\ L_0(b,d)\ge L_0(1,6/5)>39/20.
\]

For the first endpoint use the square comparisons

\[
L_0(6/5,1)=\frac{\sqrt{43}}5+\frac5{\sqrt{61}}
>\frac{1311}{1000}+\frac{64}{100}=\frac{1951}{1000}.
\]

For the second use

\[
L_0(1,6/5)=\sqrt{86/61}+\frac6{\sqrt{61}}
>\frac{237}{200}+\frac{153}{200}=\frac{39}{20}.
\]

It remains to exclude `1<=b,d<6/5` under `R<=10`. Set

\[
A=1+b+d,\qquad D_0=1+b^2+d^2.
\]

On the square `1<=b,d<=6/5`, the polynomial
`1600A^2-4761D_0` is concave in either variable separately. Its minimum
is therefore at a corner. Its values at the three distinct corners are

\[
117,\qquad154/25,\qquad583/25,
\]

all positive. Hence

\[
A/\sqrt{D_0}>69/40. \tag{17}
\]

Also `c>=max(b,d)>=D_0/A`. The second inequality follows, for example
when `b>=d`, from
`bA-D_0=(b-1)+d(b-d)>=0`. The function

\[
\frac{A+c}{\sqrt{D_0+c^2}}
\]

therefore decreases as `c` increases through the present range, since
its derivative has the sign of `D_0-Ac`. By (14), `c<=sqrt(D_0)`, so

\[
\frac{A+c}{\sqrt{D_0+c^2}}
\ge\frac1{\sqrt2}(1+A/\sqrt{D_0}).
\]

The elementary reciprocal-square inequality and (2) now give

\[
\begin{aligned}
R&\ge3\sqrt3\,\frac{A+c}{\sqrt{D_0+c^2}}\\
&>3\sqrt{3/2}\,\frac{109}{40}>10.
\end{aligned}
\]

The last square comparison is `320787/3200>100`. This contradicts
`R<=10`. Thus every row in the stratum (14) satisfies (6).

This is the nonpivot-pendant obstruction left by decreasing the endpoint
weight in an opposite-core-cap face. It does not cover the different
case in which the pendant vertex is attached to the distinguished row
itself.

## 7. An exact failure of a tempting linear auxiliary bound

The simpler claim `L+t/2>=39/20` is false even in the all-obtuse,
full-rank region with `R<10`. Take the connected graph

\[
w_{pi}=4,\quad w_{ij}=w_{ik}=12,\quad w_{jk}=1,
\qquad w_{pj}=w_{pk}=0.
\]

Its weights and pair norms are

\[
(a,b,c,d)=(2,2\sqrt7,\sqrt{13},\sqrt{13}),
\qquad(x,y,z)=(2\sqrt6,\sqrt{17},\sqrt{17}).
\]

Thus

\[
t=1/\sqrt7,\qquad L=2\sqrt{13/17},
\]

and positive square comparisons give

\[
L+t/2<1749/1000+189/1000=969/500<39/20.
\]

On the other hand

\[
R=(1+\sqrt7+\sqrt{13})(1/\sqrt6+4/\sqrt{17})
<\frac{7252}{1000}\frac{13785}{10000}
=\frac{99968820}{10000000}<10.
\]

The displayed upper bound uses
`sqrt(7)<2646/1000`, `sqrt(13)<3606/1000`,
`1/sqrt(6)<4083/10000`, and `4/sqrt(17)<9702/10000`, each verified by
squaring positive quantities. The graph realization in Section 1 makes
this an exact full-rank normal example. It refutes only this auxiliary
linear estimate, not the uniform-star row condition (6).

## 8. Remaining work

The uniform-star certificate would prove the all-obtuse `5/2` theorem
if (6) held throughout the unique-minimum region `R<10`. The arguments
above establish several local reductions and sparse-graph row strata;
they do not yet provide an exhaustive minimization proof. In particular,
the direct-cap face and its multiple-cap specializations must be handled
with all active constraints retained. A proof on a stationary or
symmetric subfamily must not be substituted for that missing boundary
argument.

The [boundary-descent note](obtuse_row_boundary_descent.md) now removes
the whole opposite-core-cap face, including its pendant endpoint, and
derives the exact ordered stationary system on a single direct-cap face.
That ordered system and the distinct hub-pendant interior are still open.
