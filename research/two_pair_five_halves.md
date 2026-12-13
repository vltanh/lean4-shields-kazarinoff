# A complete two-pair family and its stationary classification

Research proof, 2026-12-13. The unrestricted `5/2` theorem remains open.
This note proves the sharp coefficient on a full three-parameter family
of nondegenerate tetrahedra. It does not assert that arbitrary tetrahedra
can be symmetrized into this family without increasing the ratio.

## 1. The family and the exact distance sum

Let `0<c,d<1` and use the four unit normals

\[
u_1=(\sqrt{1-c^2},0,c),\quad
u_2=(-\sqrt{1-c^2},0,c),
\]
\[
u_3=(0,\sqrt{1-d^2},-d),\quad
u_4=(0,-\sqrt{1-d^2},-d).
\]

Give the first pair height `a` and the second pair height `b`, where
`a,b>=0` and `a+b>0`. The normals span three dimensions and have positive
balancing coefficients proportional to `(d,d,c,c)`. The pair distances
are

\[
q_{12}=a/c,\qquad q_{34}=b/d,\qquad
q_{ij}=q=\sqrt{\frac{a^2+b^2+2cdab}{1-c^2d^2}}
\quad(i\le2<j).
\]

The cross inner products are `-cd<0`, so the cross-pair formula has both
constraints active whenever `a,b>0`; it extends to zero heights by
continuity. Consequently

\[
Q=a/c+b/d+4q,\qquad H=2(a+b).
\tag{1}
\]

We prove `Q>(5/2)H` throughout this open normal family.

## 2. A scalar square inequality

**Lemma.** For `1<=x,y<=5`, put

\[
F(x,y)=(5-x)^2+(5-y)^2
       -\frac{2(5-x)(5-y)}{xy}.
\]

Then `F(x,y)<=16`. Equality occurs only at `(x,y)=(1,5)` or `(5,1)`.

**Proof.** The function is continuous on its compact square. On `x=1`,

\[
16-F(1,y)=\frac{(5-y)(y^2-5y+8)}y\ge0,
\]

because `y^2-5y+8=(y-5/2)^2+7/4>0`. On `x=5`,

\[
16-F(5,y)=(y-1)(9-y)\ge0.
\]

The other two edges follow by symmetry. At an interior critical point,
differentiation gives

\[
(5-x)x^2y=5(5-y),\qquad
(5-y)y^2x=5(5-x).
\tag{2}
\]

Set `z=xy`. Multiplication and cancellation of positive factors give
`z^3=25`, so `1<z<3`. Subtracting the two equations after division by
the common factor `xy` shows that either `x=y`, or
`x+y=5-5/z`. In the latter case,

\[
z^2\big((x+y)^2-4xy\big)
 =25(z-1)^2-4z^3
 =25(z-3)(z+1)<0,
\]

contradicting `(x+y)^2-4xy=(x-y)^2>=0`. Hence an interior critical
point is on the diagonal. For `x=y=1+w`, `0<=w<=4`, the exact identity

\[
\frac{x^2}{2}\big(16-F(x,x)\big)
 =w^3(6-w)+8(w-1)^2>0
\tag{3}
\]

settles every diagonal point. The two nonnegative terms cannot vanish
simultaneously. Thus no interior maximizer reaches sixteen, and the
boundary formulas give precisely the two equality cases. This is a
compactness and elementary differentiation proof; no sampled grid or
numerical comparison is used. ∎

## 3. The strict five-halves inequality

Put `A=5-1/c`, `B=5-1/d`, and `z=cd`. By (1), the desired claim is

\[
Aa+Bb<4q.
\tag{4}
\]

If `c<1/5`, then `A<0` and `B<4`, while `q>=max(a,b)`. These facts
prove (4), including either zero-height endpoint. The case `d<1/5`
is symmetric.

Otherwise `c,d>=1/5`, so `A,B>=0`. Apply the lemma with `x=1/c`,
`y=1/d`. Since `c,d<1`, its equality cases are excluded, giving

\[
A^2+B^2-2zAB<16.
\tag{5}
\]

The exact square identity

\[
\begin{aligned}
&(A^2+B^2-2zAB)(a^2+b^2+2zab)
 -(1-z^2)(Aa+Bb)^2\\
&\hspace{2cm}=\big((B-zA)a-(A-zB)b\big)^2\ge0
\end{aligned}
\tag{6}
\]

combined with (5), `0<z<1`, and `a+b>0` yields (4). Therefore

\[
\boxed{Q>\frac52H.}
\tag{7}
\]

## 4. Actual closed-face realization and sharpness

For `a,b>0`, let

\[
T=\{x\in\mathbb R^3:u_i\cdot x\le h_i\text{ for all }i\},
\qquad(h_1,h_2,h_3,h_4)=(a,a,b,b).
\]

Positive enclosure makes this a bounded nondegenerate tetrahedron with
the origin strictly inside. Each facet foot `h_i u_i` lies in its closed
facet: its scalar product with the paired normal is at most `h_i`, and
its scalar products with the opposite pair are negative.

The two same-pair edge feet are `(0,0,a/c)` and `(0,0,-b/d)`; they
satisfy the remaining inequalities. A cross-pair foot is a positive
combination of its two normals. Replacing either of those normals by
its paired counterpart decreases the corresponding scalar product by
twice a nonnegative transverse term. Hence every cross-pair foot also
lies in the actual closed edge. Thus `Q` and `H` are exactly the actual
closed-edge and closed-face distance sums at the origin.

The coefficient is sharp within this family. Take
`c=sqrt(1-epsilon^2)`, `d=epsilon`, `a=1`, and `b=epsilon^2`, with
`0<epsilon<1` tending to zero. Formula (1) gives `Q->5` and `H->2`,
while all configurations in this interval are nondegenerate and have
the origin strictly inside.

## 5. Full critical points in the family are regular

This is a separate exact check of the unrestricted stationary system.
At a critical point with `a,b>0`, differentiating (1) in `c,d` and
using the common cross-pair derivative weight `k=q lambda_a lambda_b`
gives

\[
a/c^2=4dk,\qquad b/d^2=4ck,
\]

so `a/c=b/d=v>0`. Write `q=vw`, `z=cd`, and

\[
w^2=\frac{c^2+d^2+2c^2d^2}{1-c^2d^2}.
\]

Equality of the two height-row derivatives gives

\[
(c-d)\left[-\frac1{2cd}
       +\frac{2(1-cd)}{(1-c^2d^2)w}\right]=0.
\]

If `c!=d`, then `w=4z/(1+z)`. The normal equation becomes
`c^2+d^2=1/z-2-z`. Substitution into the displayed formula for `w^2`
and clearing positive denominators gives

\[
(z-1)(3z-1)(6z^2+3z+1)=0.
\]

Since `0<z<1`, this forces `z=1/3` and `c^2+d^2=2/3=2cd`, a
contradiction to `c!=d`. Thus `c=d`, and the normal equation reduces
to `(1-c^2)^(3/2)=2sqrt(2)c^3`, so `c=d=1/sqrt(3)` and `a=b`.
The unique full critical point is regular and has ratio `3sqrt(3)/2`.

Neither this classification nor (7) establishes a reduction from an
arbitrary full-dimensional positive basis to the two-pair family.
That unrestricted reduction is still missing.
