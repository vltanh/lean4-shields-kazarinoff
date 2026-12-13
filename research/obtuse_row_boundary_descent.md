# Boundary descents and the remaining direct-cap row equations

Research note, 2026-12-13. This note proves an explicit descent on an
opposite-core-cap face of the all-obtuse row problem, and gives exact
necessary conditions on the remaining single direct-cap face. The latter
conditions are **a localization, not an exclusion**. The complete
all-obtuse and unrestricted `5/2` inequalities remain unproved here.

All arguments below are analytic. No numerical output is a premise.
No Lean compiler, elaborator, Lake build, tests, or CI were run.

## 1. Domain and row objective

Use the scalar notation of
[`all_obtuse_row_reduction.md`](all_obtuse_row_reduction.md). The pivot
has weight `a`, the distinguished core row has weight `b`, and the other
weights are `c,d`. In the remaining unique-minimum region,

\[
0<a<b,c,d.
\]

The three positive opposite-pair norms satisfy

\[
x^2+y^2+z^2=a^2+b^2+c^2+d^2,
\tag{1}
\]

\[
\begin{aligned}
x^2&\le a^2+b^2,&x^2&\le c^2+d^2,\\
y^2&\le a^2+c^2,&y^2&\le b^2+d^2,\\
z^2&\le a^2+d^2,&z^2&\le b^2+c^2.
\end{aligned}
\tag{2}
\]

The scale-invariant reciprocal quantity and row objective are

\[
R=(a+b+c+d)(1/x+1/y+1/z)\le10,
\]

\[
F={c\over z}+{d\over y}+f(t),\qquad
t={a^2+b^2-x^2\over2ab},\qquad
f(t)={5t+\sqrt{11+25t^2}\over6}.
\tag{3}
\]

The desired sufficient row bound is `F>=5/2`. A cap equality in (2)
means that its corresponding conductance
`w_ij=(alpha_i^2+alpha_j^2-d_ij^2)/2` is zero.

## 2. An opposite-core cap has an explicit feasible descent

Suppose

\[
y^2=b^2+d^2.
\tag{4}
\]

This is the cap for the core pair joining the distinguished row `b` to
the endpoint `d`. Equation (1) simplifies to

\[
x^2+z^2=a^2+c^2.
\tag{5}
\]

Hold `a,b,c,x,z` fixed, decrease `d`, and set `y=sqrt(b^2+d^2)`.
Equation (5) shows that (1) is preserved exactly. The value of `t` is
unchanged and

\[
{dF\over dd}={b^2\over(b^2+d^2)^{3/2}}>0.
\tag{6}
\]

Thus decreasing `d` strictly lowers the row objective.

It also strictly lowers `R`. Put
`S=a+b+c+d` and `V=1/x+1/y+1/z`. Along this path,

\[
{dR\over dd}=V-{Sd\over y^3}.
\tag{7}
\]

The two direct caps and the minimum-weight inequalities give

\[
x^2\le a^2+b^2\le d^2+b^2=y^2,
\qquad
z^2\le a^2+d^2\le b^2+d^2=y^2.
\]

Hence `V>=3/y`. Moreover (5) and the same two direct caps imply

\[
c^2\le a^2+b^2+d^2<(b+d)^2,
\]

where the strict inequality uses `a^2<=bd<2bd`. Therefore

\[
S<a+2b+2d\le3b+2d,
\]

and

\[
3y^2-Sd
>3b^2+d^2-3bd
=\left(d-{3b\over2}\right)^2+{3b^2\over4}>0.
\tag{8}
\]

Equations (7)--(8) prove `dR/dd>0`. In particular, this descent remains
feasible even when the starting point satisfies `R=10`.

If (4) is the only active cap, a sufficiently small decrease of `d`
preserves all other strict caps and the unique-minimum condition. Thus
no local row minimum can have (4) as its sole active cap.

### Extension to other active caps

Along the same path, the caps `x^2<=a^2+b^2` and `z^2<=b^2+c^2` are
unchanged, and `y^2<=a^2+c^2` improves. The only caps whose right sides
decrease are

\[
x^2\le c^2+d^2,\qquad z^2\le a^2+d^2.
\]

The first cannot become equality while `d>=a`: by (5),
`x^2=a^2+c^2-z^2<c^2+d^2`. Therefore the only possible cap obstruction
is

\[
z^2=a^2+d^2.
\tag{9}
\]

Together, (4) and (9) say that the vertex of weight `d` has zero
conductances to both `a` and `b`; it is pendant at `c`. This is exactly
the nonminimum-pendant row proved in
[`all_obtuse_row_reduction.md`](all_obtuse_row_reduction.md).

More explicitly, decrease `d` until
`d_0=max(a,sqrt(max(0,z^2-a^2)))`. All caps remain valid on this closed
path, and all weights and pair norms stay positive. The associated
Laplacian stays connected: a disconnected graph with four positive
degrees would have two two-vertex components, forcing one opposite-pair
norm to vanish. Thus the full-rank reciprocal theorems apply at the
endpoint as well. If `d_0=a`, the endpoint has a repeated minimum weight and still
has `R<=10`, contradicting
[`tied_minimum_obtuse.md`](tied_minimum_obtuse.md). Otherwise (9) holds
at the endpoint, whose row bound is supplied by the nonminimum-pendant
theorem. Since both `F` and `R` decrease along the path, a starting
point with `F<5/2` would give a forbidden endpoint with `F<5/2`.

Consequently (4), and the corresponding face obtained by interchanging
`c,y` with `d,z`, is completely disposed of by these established results.

## 3. Coordinates on a single direct-cap face

The different cap

\[
y^2=a^2+c^2
\tag{10}
\]

sets the conductance from the pivot to the core vertex `c` to zero.
Assume for this section that **all five other caps are strict**.
Normalize `a=1` and put `p=w_ab`. Then the remaining pivot conductance
is `w_ad=1-p`, so

\[
0<p<1,\qquad b,c,d>1,
\]

\[
x^2=1+b^2-2p,\qquad
y^2=1+c^2,\qquad
z^2=d^2-1+2p,\qquad t=p/b.
\tag{11}
\]

The other three conductance conditions are the strict caps

\[
x^2<c^2+d^2,\qquad
y^2<b^2+d^2,\qquad
z^2<b^2+c^2.
\]

Thus `(b,c,d,p)` are ordinary local coordinates on this face. Put

\[
S=1+b+c+d,\qquad V=1/x+1/y+1/z,
\qquad l=f'(t)={5+25t/\sqrt{11+25t^2}\over6}>0.
\]

The row derivatives are

\[
F_b=-{p l\over b^2}<0,\qquad
F_c={1\over z}-{dc\over y^3},\qquad
F_d={1\over y}-{cd\over z^3},\qquad
F_p=-{c\over z^3}+{l\over b}.
\tag{12}
\]

The reciprocal derivatives are

\[
R_b=V-{Sb\over x^3},\quad
R_c=V-{Sc\over y^3},\quad
R_d=V-{Sd\over z^3},\quad
R_p=S\left({1\over x^3}-{1\over z^3}\right).
\tag{13}
\]

If `R<10`, increasing `b` slightly lowers `F` by (12) and preserves
all constraints. Therefore any local minimum in the relative interior
of this single-cap face must have

\[
R=10.
\tag{14}
\]

The separate one-variable observation

\[
F_{cc}={d(2c^2-1)\over y^5}>0
\]

shows convexity in `c` with the other local coordinates fixed. At an
unconstrained `c` optimum one would have `dz=y^3/c`; this observation
does not remove the active reciprocal constraint (14).

## 4. No abnormal reciprocal multiplier on this face

The gradient of `R` in the four coordinates (11) never vanishes.
Indeed, suppose all four expressions in (13) vanished. The `p`
equation would give `x=z`; the `b,d` equations would then give `b=d`.
Equation (11) would force `p=1/2`, hence `x=z=b`.

The `b` equation now reads

\[
{2\over b}+{1\over y}={1+2b+c\over b^2},
\quad\text{so}\quad b^2=(1+c)y.
\]

Comparing the `b` and `c` equations gives
`b^2=y^3/c`. Combining these two identities yields
`y^2=c(1+c)`. But (11) says `y^2=1+c^2`, so `c=1`, contradicting
the unique minimum.

Therefore the active constraint (14) has nonzero gradient. Ordinary
Lagrange multiplier conditions apply; an abnormal Fritz John
multiplier cannot replace them.

Let `nu>=0` be the multiplier for `R-10`. Since `F_b<0`, the `b`
stationarity equation forces `nu>0`. Set

\[
\ell=\nu S>0,\qquad r=V/S=10/S^2>0.
\]

The four exact stationary equations are

\[
\ell r-{\ell b\over x^3}={p l\over b^2},
\tag{15}
\]

\[
{1\over z}+\ell r={c(d+\ell)\over y^3},\qquad
{1\over y}+\ell r={d(c+\ell)\over z^3},
\tag{16}
\]

\[
{l\over b}+{\ell\over x^3}={c+\ell\over z^3}.
\tag{17}
\]

## 5. Exact ordering forced by the single-cap equations

Every solution of (11), (14)--(17) in the relative interior of this face
must obey

\[
\boxed{b>d>c>1,\qquad x>z>y>\sqrt2.}
\tag{18}
\]

### First, `d>c` and `z>y`

Divide the two equations in (16), putting `k=ell r>0`. This gives

\[
\left({y\over z}\right)^4{1+kz\over1+ky}
={c(d+\ell)\over d(c+\ell)}.
\tag{19}
\]

The left side is greater than one exactly when `y>z`, and the right
side is greater than one exactly when `c>d`.

Suppose first that `c>d`. Since `p<1`,

\[
{y^2\over z^2}>{c^2+1\over d^2+1}>{c\over d}.
\]

The last comparison follows from `(c-d)(cd-1)>0`. Moreover the left
side of (19) is greater than `(y/z)^3`, because
`(1+kz)/(1+ky)>z/y` when `y>z`. It is therefore greater than `c/d`,
whereas the right side of (19) is strictly less than `c/d`. This is a
contradiction. If `c=d`, then `y>z` by (11) and `p<1`, also
contradicting (19). Hence `c<d`, and (19) then forces `y<z`.

In particular `c<y<z` and `y^2=1+c^2>2`.

### Next, `x>z`

Suppose `x<=z`. Equation (17) would imply

\[
{l\over b}\le{c\over z^3}<{1\over z^2},
\quad\text{so}\quad z^2<b/l.
\]

Since `z^2>y^2>2`, this gives `b>2l`. Also

\[
b^2+1-2bt=x^2\le z^2<b/l,
\quad\text{hence}\quad b+1/b<2t+1/l.
\]

One has `l>=5/6`, so `b>2l>1`. The function `u+1/u` is strictly
increasing for `u>1`, yielding

\[
2l+{1\over2l}<2t+{1\over l},
\quad\text{and thus}\quad l(l-t)<1/4.
\tag{20}
\]

This is impossible. Indeed `0<t<1` and
`sqrt(11+25t^2)<=6`, so

\[
l-t\ge {5\over6}-{11\over36}t>{19\over36},
\qquad
l(l-t)>{5\over6}{19\over36}={95\over216}>{1\over4}.
\]

Therefore `x>z`.

### Finally, `b>d`

Combining (15), (17), and the second equation of (16) gives

\[
{(d-b)(c+\ell)\over z^3}
={1\over y}-l(1-t/b).
\tag{21}
\]

As `x^2>y^2>2`, equation (11) implies

\[
b>t+\sqrt{1+t^2}.
\]

Also

\[
l={5\over6}\left(1+{5t\over\sqrt{11+25t^2}}\right)
>{5\over6}\left(1+{t\over\sqrt{1+t^2}}\right),
\]

because `25(1+t^2)>11+25t^2` and `t>0`. It follows that

\[
l(1-t/b)>{5\over6}.
\]

To check the last multiplication directly, write `u=sqrt(1+t^2)`:
`1-t/b>u/(t+u)`, and `(1+t/u)u/(t+u)=1`.
Since `1/y<1/sqrt(2)<5/6`, the right side of (21) is negative.
The other factors on its left are positive, so `d<b`. This completes
the proof of (18).

The ordering (18) is a necessary condition only. No argument here
proves that the ordered stationary system has no solutions, or that
each solution has `F>=5/2`.

## 6. The distinct hub-pendant boundary remains separate

A second active cap must not be discarded when applying Section 5.
In particular, consider

\[
y^2=1+c^2,\qquad x^2=c^2+d^2.
\]

Here the conductances from `a` to `c` and from `c` to `d` both vanish:
the nonminimum vertex `c` is pendant at the distinguished row `b`.
With `p=w_ab`, the exact coordinates are

\[
0\le p\le1,\qquad c,d\ge1,\qquad
b^2=c^2+d^2+2p-1,
\]

\[
x^2=c^2+d^2,\qquad y^2=1+c^2,\qquad
z^2=d^2-1+2p,\qquad t=p/b.
\tag{22}
\]

The endpoints `p=0,1` have a pendant minimum pivot and are covered by
the attached-row and orthogonal-row results in
[`all_obtuse_row_reduction.md`](all_obtuse_row_reduction.md) and
[`pendant_pivot_orthogonal_row.md`](pendant_pivot_orthogonal_row.md).

The interior `0<p<1` is a different constrained problem from the
single-cap face: in (22), `b` is not an independent coordinate. The
stationarity equations (15)--(17) therefore cannot be imposed unchanged.
This note does not prove its row bound.

## 7. Status

The opposite-core-cap descent is complete and remains valid on `R=10`.
Together with the established repeated-minimum and nonminimum-pendant
row results, it closes that entire face.

For a single direct cap, the reciprocal boundary is necessary,
abnormal multipliers are excluded, and the exact stationary system is
localized to (18). The remaining ordered system and the distinct
hub-pendant interior (22) remain open here. These local reductions do
not establish the full all-obtuse certificate or the unrestricted
edge--face optimum.
