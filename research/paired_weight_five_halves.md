# Polar reformulation and the geometric loss in the halfspace reduction

Research note, 2026-12-13. The unrestricted `5/2` coefficient remains
unproved. This note records exact geometric facts that distinguish the
actual tetrahedral problem from its sufficient halfspace relaxation.
There is no numerical premise and no claim of a completed sharp proof.

## 1. An exact reciprocal-distance reformulation

Let `u_i` be unit vectors with a positive balancing relation
`sum alpha_i u_i=0`, and suppose all heights `h_i` are positive. Set

\[
X_i=\frac{u_i}{h_i},\qquad r_i=\|X_i\|=\frac1{h_i}.
\]

Then zero lies strictly inside the tetrahedron with vertices `X_i`, since
the positive coefficients `alpha_i h_i` balance these vertices. For each
pair let `Y` be the closest point to zero on the closed segment
`[X_i,X_j]`, and put `d=norm(Y)>0`. The defining projection inequality is

\[
Y\cdot X_i\ge d^2,\qquad Y\cdot X_j\ge d^2.
\]

Thus `z=Y/d^2` satisfies `u_i dot z>=h_i` and
`u_j dot z>=h_j`, and has norm `1/d`. Conversely write
`Y=t X_i+(1-t)X_j`, `0<=t<=1`. Any feasible `z` satisfies

\[
Y\cdot z=t\frac{u_i\cdot z}{h_i}
 +(1-t)\frac{u_j\cdot z}{h_j}\ge1.
\]

Cauchy--Schwarz gives `norm(z)>=1/d`. Consequently the exact two-halfspace
distance is

\[
\boxed{q_{ij}=\frac1{\operatorname{dist}(0,[X_i,X_j])}.}
\tag{1}
\]

The positive-height halfspace target is therefore precisely

\[
\sum_{i<j}\frac1{\operatorname{dist}(0,[X_i,X_j])}
 \ge\frac52\sum_i\frac1{\|X_i\|}
\tag{2}
\]

for every nondegenerate enclosing tetrahedron of polar vertices.
Equation (2) is a reformulation, not a proved reciprocal inequality.
Zero heights require a separate argument or a limit in which polar
vertices escape to infinity; division by a zero height is not allowed.

## 2. What strict pair activity gives in actual geometry

Given a full positive normal basis and positive heights, form

\[
T=\{x:u_i\cdot x\le h_i\text{ for every }i\}.
\]

This is a bounded nondegenerate tetrahedron containing zero in its
interior. Suppose every two-halfspace minimizer has both constraints
strictly active in the dual sense. Then, for every distinct pair,

\[
h_j>(u_i\cdot u_j)h_i.
\]

The perpendicular foot `h_i u_i` lies on facet `i` and strictly inside
every other defining halfspace. Hence every `h_i` is the distance to its
actual closed facet, and the true facet sum is exactly `H=sum h_i`.

This applies at a full-rank stationary configuration of the halfspace
problem: strict pair activity is derived in
[`global_halfspace_closure.md`](global_halfspace_closure.md), Section 2.

The same conclusion does not follow for the six edge feet. A pair
minimizer belongs to the intersection of its two supporting planes, but
it must also satisfy the other two upper halfspace constraints to belong
to the actual closed edge. Those are additional inequalities.

## 3. An exact all-active example with strict edge loss

Take

\[
u_1=(1,0,0),\quad u_2=(0,1,0),\quad
u_3=\frac{(1,1,1)}{\sqrt3},\quad
u_4=\frac{(-2,-2,-1)}3,
\qquad h_1=h_2=h_3=h_4=1.
\]

These are unit normals spanning three dimensions. Their strictly
positive balancing coefficients are proportional to
`(1,1,sqrt(3),3)`, because

\[
u_1+u_2+\sqrt3\,u_3+3u_4=0.
\]

All distinct inner products lie strictly between `-1` and `1`. Since the
heights are equal and positive, every pair has two strictly positive
dual coefficients. Every facet foot is therefore in its actual facet.

Nevertheless, for the pair `1,2`, the relaxed minimizer is `(1,1,0)`,
with norm `sqrt(2)`. It violates the third upper constraint because
`u_3 dot (1,1,0)=2/sqrt(3)>1`. In the actual tetrahedron the edge is

\[
\{(1,1,z):-7\le z\le\sqrt3-2\}.
\]

Since `sqrt(3)-2<0`, its closest point is the endpoint
`(1,1,sqrt(3)-2)`, and its actual distance is

\[
\sqrt{2+(\sqrt3-2)^2}
 =\sqrt{9-4\sqrt3}>\sqrt2=q_{12}.
\tag{3}
\]

The final comparison follows from `7>4sqrt(3)`, whose squared comparison
is `49>48`. Thus strict pair activity alone does not make the edge
relaxation exact, even when all facet projections are interior. The
example is not asserted to be stationary under normal variations.

## 4. Equal heights at a full stationary point force regularity

There is one short classification that uses both kinds of stationarity.
Suppose all four heights equal a positive number `h`, the normals form a
full positive basis, and both the normals and the heights are stationary
under the constraints in `global_halfspace_closure.md`. Then every pair
has symmetric dual coefficients

\[
\lambda_{ij}=\lambda_{ji}
 =\frac1{\sqrt{2+2s_{ij}}},\qquad
q_{ij}=2h\lambda_{ij}.
\]

The rank-one stress equation becomes

\[
2h\lambda_{ij}^3=\tau\alpha_i\alpha_j.
\]

Put `beta_i=alpha_i^(1/3)>0` and `c=(tau/(2h))^(1/3)>0`.
Then `lambda_ij=c beta_i beta_j`. Height stationarity, with
`B=sum beta_i`, says

\[
c\beta_i(B-\beta_i)=\kappa\qquad\text{for every }i.
\]

Subtract two such equations. Either `beta_i=beta_j` or
`B=beta_i+beta_j`. The latter is impossible because the other two
`beta` values are positive. Hence all balancing coefficients are equal,
all off-diagonal inner products are equal, and the enclosing relation
forces `s_ij=-1/3`. The configuration is regular, with

\[
\kappa=\frac{3\sqrt3}{2}>\frac52.
\]

This closes only the equal-height part of the stationary system.
It supplies no argument forcing unequal stationary heights to become
equal. The unrestricted proof still needs to handle that missing case
or exploit the actual edge constraints from Section 2 directly.

## 5. A valid two-pair symmetrization

The complete two-pair inequality in
[`two_pair_five_halves.md`](two_pair_five_halves.md) extends beyond the displayed
orthogonal-plane, equal-pair-height coordinates in that note.

**Theorem.** Suppose four unit normals span three dimensions and satisfy

\[
\alpha(u_1+u_2)+\beta(u_3+u_4)=0,
\qquad\alpha,\beta>0.
\]

For every nonnegative height vector with `H>0`, their exact halfspace
distances satisfy `Q>(5/2)H`.

The condition is a positive balancing relation with two equal pairs of
coefficients. It does not hold for an arbitrary positive basis.

### Convexity of a pair distance in its inner product

For fixed nonnegative heights `a,b`, the exact pair distance `f(s)` is
convex on `-1<s<1`. If both heights vanish this is immediate. In a
two-active interval put `D=1-s^2` and `x=D lambda mu`, as in
`global_halfspace_closure.md`. Then

\[
f''(s)=\frac{f(s)}{D^2}(D-4sx-x^2),
\qquad \max(0,-s)\le x\le\frac{1-s}{2}.
\]

The bracket is a concave quadratic in `x`, so its minimum on this
interval is at an endpoint. At the upper endpoint it is
`3(1-s)^2/4>0`. At the lower endpoint it is `D>0` if `s>=0`, and
`1+2s^2>0` if `s<=0`. Thus `f''>0` on every two-active interval.
In the one-active interval `f(s)=max(a,b)` is constant. At the switch
the active derivative `f'(s)=-f lambda mu` tends to zero, matching
the constant branch. This proves convexity across the switch as well.

For fixed normals the pair distance is also convex in `(a,b)`: convex
combinations of two feasible minimizing points are feasible for the
corresponding convex combination of thresholds, and the norm is convex.
Hence `Q` is convex in the full height vector.

### First average the heights using an actual symmetry

Neither pair sum can vanish in a full-rank positive basis. Choose the
common pair-sum axis so that, for suitable planar unit vectors `v,w`,

\[
u_1=c e+\sqrt{1-c^2}\,v,\quad
u_2=c e-\sqrt{1-c^2}\,v,
\]
\[
u_3=-d e+\sqrt{1-d^2}\,w,\quad
u_4=-d e-\sqrt{1-d^2}\,w,
\]

where `0<c,d<1`, `v,w` are perpendicular to `e`, and `-1<v dot w<1`.
The equality of the two axial components in each pair follows from the
unit lengths. The strict inequalities follow from full rank and positive
enclosure.

Rotation by pi about `e` swaps both pairs. Consequently `Q` has the
same value at heights `(h1,h2,h3,h4)` and `(h2,h1,h4,h3)`. Convexity in
the heights gives

\[
Q(h_1,h_2,h_3,h_4)\ge Q(a,a,b,b),
\qquad a=\frac{h_1+h_2}{2},\quad b=\frac{h_3+h_4}{2}.
\tag{4}
\]

This averaging preserves `H=2(a+b)`.

### Then make the pair planes orthogonal

Put `t=v dot w`, `s_0=-cd`, and
`K=sqrt(1-c^2)sqrt(1-d^2)`. After (4), the four cross terms sum to

\[
2f(s_0+Kt)+2f(s_0-Kt)\ge4f(s_0)
\tag{5}
\]

by the just-proved convexity in `s`. The two same-pair terms do not
depend on `t`. Thus replacing the two pair planes by perpendicular
planes does not increase `Q` and leaves `H` unchanged. The resulting
configuration is exactly the family in `two_pair_five_halves.md`, for
which the strict `5/2` inequality has a complete analytic proof.
Combining that theorem with (4)--(5) proves the assertion.

The proof includes arbitrary initial heights, including zero heights,
and arbitrary angle between the two pair planes. It does not assume
equal initial heights or orthogonal initial planes.

### Why the order and the equal-pair hypothesis matter

Making the planes orthogonal while keeping arbitrary unequal heights
need not lower the objective. For example take `c=d=1/sqrt(3)` and
heights `(1,1/2,1,1/2)`, and vary `t` near zero. At `t=0` all six
off-diagonal normal products are `-1/3`. Only the cross terms change,
and direct differentiation gives

\[
Q'(0)=\frac23\left(-\frac{9\sqrt3}{8}
                  +\frac{315}{16\sqrt{114}}\right)<0.
\tag{6}
\]

The strict comparison follows from
`315^2<18^2*342`. Hence a small positive `t` has smaller `Q` than
the orthogonal configuration with the same unequal heights.
All heights are positive, and all normal products remain negative for
sufficiently small `t`; the associated facet and edge feet are then
inside their actual closed faces. Thus this failure occurs in genuine
nondegenerate tetrahedral geometry.

The valid argument first averages the heights by the common half-turn
symmetry. For a generic positive basis with four unequal balancing
coefficients, that symmetry is unavailable. No step here shows that a
global minimizer must have the required equal coefficient pairs. This
is the remaining obstacle to turning this symmetrization into an
unrestricted proof.
