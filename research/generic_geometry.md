# Actual closed-edge geometry: removing the closed-facet obstruction

Research note, 2026-12-13. This note does **not** prove the unrestricted
coefficient `5/2`. Its main result is an analytic equivalence between the
closed-facet and supporting-plane inequalities with the **actual
closed-edge numerator**, for constants at most `5/2`. Sections 2--7 give
an unpenalized stationary reduction; Sections 8--11 add a coercive
penalty, treat observation points on a facet, and prove the full transfer.
Sections 12--13 give equality of the two optimal constants and a
transfer theorem for nonnegative mixtures of edge and vertex distances.
No numerical claim is a proof input, and
no Lean compiler or build was run.

## 1. Statement and its precise scope

The main theorem applies to every point in the **closed** hull of a
nondegenerate tetrahedron: for `0<C<=5/2`, a universal inequality
`E>=C H_pl` is equivalent to `E>=C H_cl`, where `E` is the sum of the
six actual closed-edge distances, `H_pl` the sum of supporting-plane
distances, and `H_cl` the sum of closed-facet distances. The proof uses
the existing unrestricted `9/4` bound, a positive vertex-radius penalty
to obtain compactness, and the support lemmas below. It does not assume
that the unpenalized infimum is attained.

The first part of the proof establishes a more local reduction.
Translate the observation point to zero. Let `A_1,...,A_4` be an affinely
independent tetrahedron with zero strictly inside. Write

\[
 E=\sum_{i<j}d_{ij},\qquad
 d_{ij}=\operatorname{dist}(0,[A_i,A_j]),\qquad
 H=\sum_i h_i,\qquad
 h_i=\operatorname{dist}(0,\operatorname{conv}\{A_j:j\ne i\}).
\]

All these distances are positive. The following statements are proved
below.

1. At a stationary configuration of `E/H` with value `kappa>2`, no
   closest facet point is a vertex. The off-diagonal zero pattern of its
   facet-foot barycentric matrix is either empty, one incidence, or a
   directed path of length two.
2. In either nonempty case, there is a continuous deformation through
   tetrahedra strictly containing zero along which `E` and `H` first
   remain constant and then `E` decreases strictly while `H` stays
   constant.
3. Consequently, **at every attained global minimum with value greater
   than two and with zero strictly inside a nondegenerate tetrahedron,
   every closest facet point lies in the relative interior of its facet.**

The word *attained* matters for these first three statements:
normalization by the edge-distance sum does not bound all vertex radii.
Sections 8--11 avoid assuming attainment of the unpenalized infimum and
treat an observation point on a facet. This note does not prove that the
six nearest edge points are interior to their edges, and does not close
the remaining supporting-plane `5/2` inequality.

## 2. Differentiability and the sign of the actual stress

For each edge let `x_e` be the four-coordinate barycentric vector of its
nearest point, padded by zeros off that edge. For facet `i`, let `y_i` be
the barycentric vector of its nearest point, with `(y_i)_i=0`.
Every such vector has nonnegative entries summing to one. Let `V` be the
`4 x 3` matrix with rows `A_i`, and let `w>0` be the barycentric vector of
zero, normalized by `sum w_i=1`.

The nearest point on each closed simplex is unique. Its barycentric
coordinates are unique because the corresponding vertices are affinely
independent. Minimizing the squared norm over the fixed compact
coefficient simplex therefore gives the usual envelope derivative even
when a minimizing coefficient is zero. Since each distance is positive,
taking its square root preserves differentiability. In particular, at a
stationary ratio `kappa=E/H`, arbitrary small vertex changes give

\[
 MV=0,\qquad
 M=\sum_e\frac{x_ex_e^{\mathsf T}}{d_e}
       -\kappa\sum_i\frac{y_iy_i^{\mathsf T}}{h_i}.
\tag{1}
\]

The admissibility conditions (affine independence and strict containment
of zero) are open, so no vertex variation has been excluded. The matrix
`V` has rank three, and `ker V^T=span(w)`. Symmetry in (1) consequently
implies `M=tau ww^T`.

Every edge belongs to exactly two facets, and its distance is at least
both corresponding facet distances. Thus

\[
 \sum_e\frac1{d_e}
 \le\frac12\sum_e\left(\frac1{h_{i(e)}}+\frac1{h_{j(e)}}\right)
 =\frac32\sum_i\frac1{h_i}.
\]

Evaluating (1) on the all-ones vector proves

\[
 \tau=\sum_e\frac1{d_e}-\kappa\sum_i\frac1{h_i}<0
 \qquad(\kappa>3/2).
\tag{2}
\]

Put `t=-tau>0`. For every distinct pair of vertices `j,k`, the
off-diagonal identity is

\[
 \kappa\sum_i\frac{(y_i)_j(y_i)_k}{h_i}
   -\frac{(x_{jk})_j(x_{jk})_k}{d_{jk}}
 =t w_jw_k>0.
\tag{3}
\]

In particular, **every vertex pair occurs with positive coefficients in
at least one closest facet point**. This conclusion uses the actual
closed edges; it does not replace them by two-halfspace distances.

## 3. A vertex facet foot would force the value two

Suppose the closest point on `BCD` is `B`. Then the nearest points on
`BC` and `BD` are also `B`. Thus

\[
 B\cdot C\ge\|B\|^2,\qquad B\cdot D\ge\|B\|^2.
\]

The positive barycentric relation of zero then gives `B dot A<0` and
hence `B dot (A-B)<0`. The nearest point on `AB` is therefore not `B`.
If it is interior, its normal is perpendicular to `A-B`; if it is `A`,
its barycentric coefficient at `B` is zero. In either case the `AB`
contribution to the derivative at vertex `B`, in direction `A-B`, is
zero.

By (3), some facet foot uses both `B,C` positively. It cannot be the
foot on `BCD`, so it is the foot on `ABC`. If that foot omitted `A`, it
would be the nearest point on `BC`, which is `B`, a contradiction.
Therefore the `ABC` foot is interior. The same reasoning makes the
`ABD` foot interior.

Now take the scalar product of vertex-`B` stationarity with `A-B`.
The two edge terms `BC,BD` each contribute
`B dot (A-B)/||B||`; the `AB` term contributes zero. The `BCD` term in
the facet sum contributes `kappa B dot (A-B)/||B||`, while the `ABC`
and `ABD` normals are perpendicular to `A-B`. Hence

\[
 (2-\kappa)\frac{B\cdot(A-B)}{\|B\|}=0,
\]

which forces `kappa=2`. In particular a stationary ratio greater than
two has no vertex facet foot.

## 4. All possible partial facet supports

Draw a directed incidence `i -> j` when `i!=j` and `(y_i)_j=0`.
Section 3 gives at most one outgoing incidence at each index. There is
also at most one incoming incidence: if a column occurred positively in
only one row, that row could pair the column vertex with at most two of
the other three vertices, contradicting (3).

There cannot be two incidences `i -> j` and `k -> l` with all four
indices distinct. The pair `j,l` can occur only in rows `i,k`, and both
would give it product zero, contradicting (3).

Two-cycles are geometrically impossible. If `i -> j` and `j -> i`,
both facet feet are the same interior foot `Z` of the complementary
edge. Projection optimality in the two facets gives
`Z dot A_m >= ||Z||^2>0` for all four vertices. This contradicts their
positive enclosing relation.

Three-cycles are also geometrically impossible. Relabel a putative cycle
as `1 -> 2 -> 3 -> 1`, and write `W=A_4`, `v_i=A_i-W` for `i=1,2,3`.
Its three facet feet are the respective interior edge feet

\[
 Z_i=W+s_i v_i,\qquad0<s_i<1,\qquad
 W\cdot v_i=-s_i\|v_i\|^2.
\]

The three unused-vertex projection inequalities give, in cyclic order,

\[
 v_3\cdot v_2\ge\frac{s_2}{s_3}\|v_2\|^2,\quad
 v_1\cdot v_3\ge\frac{s_3}{s_1}\|v_3\|^2,\quad
 v_2\cdot v_1\ge\frac{s_1}{s_2}\|v_1\|^2.
\]

Multiplication gives a lower bound
`||v_1||^2 ||v_2||^2 ||v_3||^2` for the product of these three inner
products. Cauchy's inequality gives the same upper bound, strictly
smaller because the three edge vectors of a nondegenerate tetrahedron
are linearly independent. This is a contradiction.

A graph with indegree and outdegree at most one consists of paths and
cycles. The preceding exclusions leave only: no incidence, one
incidence, or a directed path of length two.

In either nonempty case choose an incidence and label its excluded
facet vertex `A` and its missing coefficient vertex `B` so that:

- the nearest point on `BCD` is an interior point of `CD`;
- the nearest points on `ABC` and `ABD` are interior to those facets.

For a two-incidence path, choose its first incidence; the other two
rows are full. The support of `ACD` will not matter below.

## 5. Stationarity forces two clipped edges

We need the following geometric obstruction before using any derivative
sign. If zero is strictly inside `ABCD`, the `BCD` foot is interior to
`CD`, and the `ABC,ABD` feet are interior, then the nearest point on
`AB` **cannot be `B`**. This includes the switch where the perpendicular
line foot is exactly `B`.

The same obstruction holds with the following weaker containment
assumption, needed in Section 9: the observation point has a convex
representation in `A,B,C,D` in which the sum of the coefficients at
`A,B` is positive. The two full triangular feet are permitted to be the
observation point itself.

Here is an endpoint-valid proof. Temporarily translate `B` to zero and
call the observation point `P`. Write `A=a` and
`P=p-q a`, where `p` is perpendicular to `a`. The assertion that `B` is
the closed-edge foot is exactly `q>=0`. Decompose

\[
 C=b-s a,\qquad D=d-t a,\qquad b,d\perp a.
\]

The plane foot on `ABC` is `theta b-q a`, where
`theta=(p dot b)/||b||^2`. Its three barycentric coordinates are

\[
 s\theta-q,\qquad 1+q-(1+s)\theta,\qquad\theta.
\]

Their positivity gives `0<theta<1` and `s>q`. Likewise `t>q` and
`p dot d<||d||^2`. Let `G=Gram(b,d)` and `v=(s,t)`. Nondegeneracy makes
`G` positive definite. The stated convex representation of `P` gives
`p=z_1 b+z_2 d` with `z>=0` and `z_1+z_2<1`. The full-foot
inequalities `p dot b<||b||^2` and `p dot d<||d||^2` established above
give `(Gz)_1<G_11` and `(Gz)_2<G_22`.

Write the `CD` foot as `X=y_1 C+y_2 D`, with `y>0` and `y_1+y_2=1`.
Projection along `CD`, and comparison with the triangle vertex `B=0`,
give

\[
 Gz=Gy+\|a\|^2(v^{\mathsf T}y-q)v+\eta\mathbf1,
 \qquad \eta=P\cdot X-\|X\|^2\ge0.
\tag{4}
\]

Here `v^T y-q>0`, because both `s,t>q`. If `G_12>=G_11`, the first
coordinate of (4) contradicts `(Gz)_1<G_11`; likewise `G_12<G_22`.
The explicit two-by-two inverse therefore gives `G^-1 1>0`.
Multiplication of (4) by `1^T G^-1` yields

\[
 z_1+z_2
 =1+\|a\|^2(v^{\mathsf T}y-q)\mathbf1^{\mathsf T}G^{-1}v
   +\eta\mathbf1^{\mathsf T}G^{-1}\mathbf1>1,
\]

the required contradiction. Return now to coordinates with the
observation point zero.

Next record a useful strict sign. Suppose the nearest point `F` of
`ABC` is interior and has barycentrics
`F=aA+bB+cC`, all positive. Let `Z` be the nearest point on `BC`, and
write `d_BC=||Z||`. Projection optimality gives

\[
 Z\cdot B\ge d_{BC}^2,\qquad
 Z\cdot C\ge d_{BC}^2,\qquad
 Z\cdot F=h_{ABC}^2.
\]

The last identity holds because `F` is perpendicular to the entire
facet plane. Since `a+b+c=1`,
`a Z dot (B-A)=(a+b)Z dot B+c Z dot C-h_ABC^2`, and consequently

\[
 Z\cdot(B-A)\ge\frac{d_{BC}^2-h_{ABC}^2}{a}>0.
\tag{5}
\]

The strictness follows because the unique facet foot is not on its
closed edge. The analogous assertion holds for `BD` using `ABD`.

At the partial-support configuration chosen in Section 4, dot
vertex-`B` stationarity with `B-A`. Every facet contribution is zero:
the `BCD` foot has zero coefficient at `B`, the `ACD` row excludes `B`,
and the other two normals are perpendicular to `B-A`.

The edge `AB` contribution is zero: its nearest point cannot be `B` by
the geometric obstruction; if it is interior its normal is
perpendicular to `B-A`; if it is `A` its coefficient at `B` is zero.
By (5), each of `BC,BD`
contributes positively whenever its nearest point uses `B`. Thus both
must have zero coefficient at `B`: **their nearest points are `C,D`**.

The `AB` foot is in fact interior. If it were `A`, then
`B dot A>=||A||^2>0`; if it were `B`, then
`B dot A>=||B||^2>0`. In both cases, together with
`B dot C>=||C||^2>0` and `B dot D>=||D||^2>0`, this would make the inner
product with `B` of every vertex positive, contradicting strict
containment of zero. The endpoint cases include equality switches.

## 6. The constant-value slide and its strict improvement

Set `v=B-A` and slide the vertex to `B_t=A+t v`, starting at `t=1` and
decreasing `t`. The planes `ABC` and `ABD` stay fixed for `t>0`, while
`ACD` and all edges among `A,C,D` stay fixed.

Let `F=aA+bB+cC` be the interior foot on `ABC`. In the new triangle its
coordinates are

\[
 F=(a+b-b/t)A+(b/t)B_t+cC.
\]

It therefore remains interior for `t>b/(a+b)`. The condition that `BC`
have nearest point `C` is

\[
 g_C(t):=C\cdot(B_t-C)\ge0.
\]

At `t=1` this holds. Equation (5), applied with `Z=C`, implies
`C dot v>0`, so `g_C` is strictly increasing. At the facet-foot exit
threshold,

\[
 g_C\!\left(\frac b{a+b}\right)
 =\frac{h_{ABC}^2-\|C\|^2}{a+b}<0.
\]

Hence there is a unique unclamping threshold `t_C` with

\[
 0<\frac b{a+b}<t_C\le1.
\tag{6}
\]

Similarly define `t_D` from `ABD`; it lies strictly above that triangle's
facet-foot exit threshold. Put `t_*=max(t_C,t_D)`. Both adjacent facet
feet are interior at `t_*` and for a small interval below it.

The strict enclosing relation is also preserved at `t_*`. If the
original barycentric weights are `w_A,w_B,w_C,w_D`, the new weights
before normalization are

\[
 w_A+w_B-w_B/t,\qquad w_B/t,\qquad w_C,\qquad w_D.
\]

Containment therefore remains strict for
`t>t_0:=w_B/(w_A+w_B)`. We claim `t_0<t_*`. Otherwise both clipping
conditions would hold at `t_0`, while zero lies in the triangle
`B_{t_0}CD`. Its three vertices would all have positive inner product
with `B_{t_0}`: the two clipping inequalities give the positivity for
`C,D`, and `B_{t_0}` itself is nonzero. This is impossible. (The point
`B_{t_0}` is nonzero because zero is not on the original edge `AB`.)

Throughout `[t_*,1]`, strict containment and the two clips also force
the `AB_t` foot to be interior by the same positive-inner-product
argument as Section 5. Its distance is thus constant, including in a
small interval below `t_*`.

Let the fixed `CD` foot be `Z=uC+(1-u)D`, with `0<u<1`, and let
`d=||Z||`. Whenever both clips hold,

\[
 Z\cdot B_t
 \ge u\|C\|^2+(1-u)\|D\|^2
 =d^2+u(1-u)\|C-D\|^2>d^2.
\tag{7}
\]

Projection optimality therefore keeps `Z` as the nearest point on
`B_tCD` throughout `[t_*,1]` and also slightly below `t_*`. All four
facet distances consequently stay constant there.

For `t` in `[t_*,1]`, the edge distances are also constant: the fixed
three edges among `A,C,D`, the interior `AB_t` foot, and the clipped
distances `d_{B_tC}=||C||`, `d_{B_tD}=||D||`. Just below `t_*`, at least
one clipping inequality becomes strictly negative. The corresponding
closed-edge distance is then strictly smaller than its endpoint radius;
the other is at most its endpoint radius. Thus **`E` decreases strictly
and `H` remains exactly constant**, with zero still strictly inside.

This contradicts an attained global minimum and completes the claimed
facet-support reduction.

## 7. What remains after this reduction

Even when all facet feet are interior, a nearest edge point can be an
endpoint. In that situation at most one edge is clipped at any given
vertex: if two edges from `A` had nearest point `A`, their intervening
facet would also have nearest point `A`. Orient a clipped edge from its
nearest endpoint toward its other endpoint. Its squared vertex radius
strictly increases along the orientation. The clipped-edge graph is
therefore an acyclic graph with outdegree at most one, hence has at most
three edges. Excluding these actual-edge patterns remains a separate
task. The next sections address compactness and facet-boundary points
for the facet-support transfer.

## 8. A positive vertex penalty removes partial interior supports

Put `R=sum_i ||A_i||`, fix `epsilon>0`, and consider

\[
 J_\epsilon=\frac{E+\epsilon R}{H}.
\]

**Penalized interior theorem.** If zero is strictly inside a
nondegenerate tetrahedron and `J_epsilon` is stationary with value
`kappa>2+epsilon`, all four closest facet points are interior.

Indeed the stress matrix becomes

\[
 M_\epsilon=\sum_e\frac{x_ex_e^{\mathsf T}}{d_e}
 +\epsilon\operatorname{diag}(1/r_i)
 -\kappa\sum_i\frac{y_iy_i^{\mathsf T}}{h_i}
 =\tau ww^{\mathsf T}.
\tag{8}
\]

Each vertex belongs to three facets, so
`1/r_i <= (1/3)sum_{j!=i}1/h_j`. Consequently

\[
 \tau=\sum_e\frac1{d_e}+\epsilon\sum_i\frac1{r_i}
       -\kappa\sum_i\frac1{h_i}
 \le(3/2+\epsilon-\kappa)\sum_i\frac1{h_i}<0.
\]

Off-diagonal pair coverage is unchanged. The singleton argument in
Section 3 now gives `kappa=2+epsilon`, and so is excluded. The zero
pattern classification of Section 4 is unchanged.

Choose a partial facet `BCD` as in that section and dot vertex-`B`
stationarity with `B-A`. The endpoint-valid obstruction in Section 5
forbids the `AB` foot from being `B`. Thus the `AB` edge derivative is
zero, the `BC,BD` derivatives are nonnegative by (5), and every facet
derivative is zero. The new vertex-radius term, however, is strictly
positive:

\[
 \epsilon\frac{B\cdot(B-A)}{\|B\|}>0.
\]

The sign is exactly the failure of `B` to minimize the norm on `AB`.
This contradicts stationarity. No flat-path or attainment assumption is
needed for this penalized stationary theorem.

## 9. The penalized facet-boundary theorem

Let zero lie in the relative interior of base `ABC`, which lies in a
linear plane `L`, and let `D` lie outside `L`. Write `e` for its unit
normal pointing toward `D`, and `t=e dot D>0`. The three side-facet
distances are positive; the base-facet distance is zero. All six edge
distances and all four vertex radii are positive.

**Penalized facet theorem.** Suppose `J_epsilon` has a local minimum
over tetrahedra containing zero at this configuration, with
`kappa>2+epsilon`. Then every side-facet foot is interior to its facet.

Only stationarity under base-plane vertex changes and arbitrary apex
changes, together with the one-sided inward motion of the observation
point, will be used.

### 9.1. Every apex-base pair is covered

Use `M_epsilon` from (8), now omitting the zero-height base row from the
facet sum. Let `lambda_A,lambda_B,lambda_C>0`, summing to one, be the
base relation `lambda_A A+lambda_B B+lambda_C C=0`.

The apex equation is

\[
 \sum_j (M_\epsilon)_{Dj} A_j=0.
\]

Its component normal to `L` gives `(M_epsilon)_DD=0`. Its components in
`L` then show that, for some real `b`,

\[
 (M_\epsilon)_{iD}=b\lambda_i\qquad(i=A,B,C).
\tag{9}
\]

This argument does not assume that the apex projects to zero in `L`.

Move the observation point into the tetrahedron by `delta e`,
equivalently translating all vertices by `-delta e`. The base distance
has right derivative one. The derivative of
`E+epsilon R-kappa H_side` is
`-t sum_i(M_epsilon)_iD=-tb`. Local minimality of the full ratio
therefore gives

\[
 -tb-\kappa\ge0,\qquad b\le-\kappa/t<0.
\tag{10}
\]

Equations (9)--(10) imply

\[
 \kappa\sum_{f\text{ side}}
       \frac{(y_f)_i(y_f)_D}{h_f}
 -\frac{(x_{iD})_i(x_{iD})_D}{d_{iD}}
 =-b\lambda_i>0.
\tag{11}
\]

Thus every pair consisting of the apex and a base vertex occurs
positively in some side-facet foot.

### 9.2. No side-facet foot is a vertex

First suppose the `BCD` foot is the base vertex `B`. Then `BC,BD` have
foot `B`. The base relation gives `B dot A<0`. By (11), the `ABD` foot
uses both `B,D`; it must also use `A`, because otherwise it would be the
nearest point on `BD`, namely `B`. Thus `ABD` has an interior foot.

Dot the base-vertex `B` stationarity equation with `A-B`, an allowed
direction in `L`. The edge `AB` term vanishes; the edges `BC,BD` and
the radius penalty contribute
`(2+epsilon)B dot(A-B)/||B||`. The only nonzero facet contribution is
`kappa B dot(A-B)/||B||` from `BCD`. Hence `kappa=2+epsilon`, a
contradiction. This treats any singleton at a base vertex by relabeling.

If instead the `BCD` foot is `D`, its two edges `BD,CD` have foot `D`.
The base relation gives `D dot A<0`. Coverage (11) forces the `ABD` and
`ACD` feet to be interior. The unrestricted apex equation dotted with
`A-D` again gives `kappa=2+epsilon`.

Every side row therefore has at least two positive entries. Each base
column has at least one, by (11), and the apex column has at least two,
because a single side row could cover the apex with only two base
vertices.

### 9.3. A missing base coefficient with a full complementary row

Label base vertices `A,B,C`. Suppose the foot on `BCD` is interior to
`CD`, while the foot on `ABD` is interior. The base foot on `ABC` is
zero, also in its relative interior. The endpoint-valid obstruction
from Section 5 applies: its convex representation of the observation
point gives positive coefficients at both `A,B`. Therefore the `AB`
foot cannot be `B`.

Dot the base-vertex `B` stationarity equation with `B-A`. All
positive-height facet terms vanish: `BCD` omits `B` in its foot, `ACD`
omits `B` as a vertex, and the full `ABD` normal is perpendicular to
`B-A`. The `AB` edge term is zero. The `BC` edge term is nonnegative
by (5) applied to the full base triangle, whose height is zero; its
proof uses only `Z dot F=h^2` and remains valid at `F=0`. The `BD`
term is likewise nonnegative using `ABD`. The penalty term
`epsilon B dot(B-A)/||B||` is strictly positive. This contradicts
stationarity.

In index language, a missing base coefficient `i -> j` is therefore
impossible whenever the side row at the remaining base index is full.

### 9.4. Exhaustion of the supports

First suppose every apex entry is positive. Every extra zero is then
an arrow between base indices. Each row has at most one extra zero;
each base column is nonzero and has only two permitted side rows, so
there is at most one incoming arrow at each index. Two-cycles and
three-cycles are excluded by the same geometric arguments as Section
4. The two-cycle contradiction requires only that the base vertices
enclose zero; the three-cycle Cauchy argument requires no strict
containment assumption. Thus a nonempty base-arrow graph is one arrow
or a path of length two. Select its first arrow: its complementary row
is full, contradicting Section 9.3.

Next suppose one apex entry vanishes, say the `BCD` foot is on `BC`.
Coverage (11) forces the `ACD` foot to use `C,D`, and the `ABD` foot to
use `B,D`. Either remaining row can therefore fail to be full only by
omitting `A`. They cannot both do so, because column `A` is nonzero.
If one does, its complementary side row is full, so Section 9.3
excludes it. Both remaining rows are consequently full.

Apply the endpoint-valid obstruction with
`(A,B,C,D)` there equal to `(A,D,B,C)` here. The observation point has
a positive coefficient at `A` in the base triangle, as required.
Thus the nearest point on `AD` cannot be `D`. Dot apex stationarity
with `D-A`: the three edge terms are nonnegative, the positive-height
facet terms vanish, and the penalty term is strictly positive. This
is the same contradiction as before. There cannot be two vanished
apex entries by the apex-column support bound.

Every side row is full, proving the penalized facet theorem.

## 10. Compactness and the elementary degenerate bound

For `epsilon>0`, normalize `H=1`. The constraint that four vertices
enclose zero is closed, and `H` is continuous even when some vertices
coincide or are affinely dependent. A bound on `E+epsilon R` bounds
`R`, hence every vertex. A nonempty sublevel set of `J_epsilon` under
this normalization is therefore compact. The penalized minimum is
attained without assuming any compactness of the unpenalized ratio.

For any four vertices and any enclosing observation point, each
actual closed edge has distance at least the distances to both facets
that contain it. Thus

\[
 E\ge\sum_{i<j}\max(h_i,h_j).
\tag{12}
\]

If at most two facet heights are positive, call them `a,b>=0`; then

\[
 E\ge2a+2b+\max(a,b)\ge\frac52(a+b)=\frac52H.
\tag{13}
\]

An observation point on an edge or vertex of a nondegenerate
tetrahedron has at least two zero facet heights. The same is true for
four affinely dependent enclosing vertices. To see the latter, choose
a convex representation with minimal support. If its support has at
most two vertices, at least two facets contain it. Otherwise its
support is an enclosing noncollinear triangle. The fourth vertex is
in that triangle's affine plane. Add it to the representation along
the affine dependence, starting with a small positive coefficient at
the fourth vertex, until one of the original positive coefficients
first reaches zero. This gives a second containing facet, distinct
from the original triangle. A minimal support of four vertices is
impossible under affine dependence, since varying coefficients along
that dependence reduces the support.

Consequently a penalized minimum of value less than `5/2` occurs only
at a nondegenerate tetrahedron with the observation point strictly
inside it or in the relative interior of one facet.

## 11. Transfer theorem for the actual edge numerator

Let `H_cl` denote the sum of distances to the four closed facets and
`H_pl` the sum of distances to their four affine supporting planes.
Keep the same **actual closed-edge** sum `E` on both sides.

**Theorem.** For each `0<C<=5/2`, the following universal assertions
are equivalent:

1. `E >= C H_pl` for every nondegenerate tetrahedron and every point in
   its closed hull.
2. `E >= C H_cl` for every such tetrahedron and point.

The reverse implication follows from `H_pl<=H_cl`. For the forward
implication we use the already established unrestricted bound
`E >= (9/4)H_cl` from
[`edge_face_nine_quarters.md`](edge_face_nine_quarters.md). If
`C<=9/4`, the claimed closed-facet inequality already follows from
that bound. Suppose `9/4<C<=5/2`, assume assertion 1, and suppose a
counterexample to assertion 2 exists.

Choose `epsilon` positive and less than `1/4`, small enough that the
counterexample also satisfies

\[
 \frac{E+\epsilon R}{H_{\rm cl}}<C.
\]

By Section 10, its penalized global minimum under `H_cl=1` is
attained, with value `kappa<C<=5/2`. The elementary bound (13)
excludes affine degeneracy and observation points on an edge or
vertex. The existing `9/4` theorem also gives

\[
 \kappa\ge9/4>2+\epsilon.
\]

Apply Section 8 if the observation point is interior, and Section 9
if it is in a facet interior. In either case every positive facet
distance is attained at its perpendicular plane foot. Therefore
`H_cl=H_pl=1`. Assertion 1 now gives `E>=C`, so
`kappa=E+epsilon R>C`, contradicting `kappa<C`.

This proves the equivalence. It removes the closed-facet obstruction
without changing the edge numerator and without assuming that the
unpenalized optimal ratio is attained. It does **not** prove assertion
1 at `C=5/2`, and it does not replace distances to closed edges by
distances to their supporting lines or by two-halfspace distances.

## 12. Equality of the two optimal constants

Define

\[
 \kappa_{\rm cl}=\inf_{T,P}\frac{E(T,P)}{H_{\rm cl}(T,P)},
 \qquad
 \kappa_{\rm pl}=\inf_{T,P}\frac{E(T,P)}{H_{\rm pl}(T,P)},
\]

where `T` ranges over nondegenerate tetrahedra and `P` over their closed
hulls. The denominators are positive. The actual realizing family in
[`two_pair_five_halves.md`](two_pair_five_halves.md), Section 4, has all
facet feet in the corresponding closed facets and has ratio tending to
`5/2`. It therefore supplies the upper bound `5/2` for both infima.

Since `H_pl<=H_cl`, one has `kappa_cl<=kappa_pl`. If these constants
were different, choose `C` strictly between them, with `C<=5/2`.
The supporting-plane inequality would hold universally at `C`, while
the closed-facet inequality would fail. Section 11 excludes this.
Consequently

\[
 \boxed{\kappa_{\rm cl}=\kappa_{\rm pl}.}
\]

Thus the unrestricted optimal-value question is exactly equivalent to
the supporting-plane question with the actual closed-edge numerator.
Neither infimum is identified as `5/2` by this argument.

## 13. Transfer for mixtures of edge and vertex distances

Let `a,b>=0`, not both zero, and keep `R=sum_i||A_i-P||`. Set

\[
 B(a,b)=\frac52a+2\sqrt2\,b.
\]

**Mixed transfer theorem.** For any `0<C<=B(a,b)`, the universal
inequalities

\[
 aE+bR\ge C H_{\rm pl}
 \quad\hbox{and}\quad
 aE+bR\ge C H_{\rm cl}
\]

are equivalent on all nondegenerate tetrahedra and their closed hulls.
Here `B(a,b)` is a **range in which transfer is proved**, not a claim
about the optimal constant of the mixed numerator.

Besides `E>=(9/4)H_cl`, use the established analytic vertex bound
`R>=2sqrt(2) H_cl` from
[`unrestricted_hand_proof.md`](unrestricted_hand_proof.md). Its
coplanar and edge-boundary versions, including repeated vertices, are
given in [`closed_face_transfer.md`](closed_face_transfer.md). These
provide the universal lower bound

\[
 aE+bR\ge L(a,b)H_{\rm cl},\qquad
 L(a,b)=\frac94a+2\sqrt2\,b,
\]

and the degenerate or edge-boundary lower bound
`aE+bR>=B(a,b)H_cl`, using (13) for the edge part.

For `C<=L(a,b)` the claimed closed-facet inequality is already known.
Otherwise assume the supporting-plane inequality and a closed-facet
counterexample. Add a small positive penalty `delta R`, choosing it so
the counterexample remains strict and

\[
 0<\delta<L(a,b)-(2a+b)
       =\frac14a+(2\sqrt2-1)b.
\]

The objective `[aE+(b+delta)R]/H_cl` is coercive under `H_cl=1`, so
its minimum is attained. Its value `kappa` is less than `C<=B(a,b)`
and at least `L(a,b)>2a+b+delta`. Degenerate tetrahedra and
edge-boundary observation points are excluded by the preceding bound.

For clarity, the support arguments apply with exactly these weighted
coefficients. Write `beta=b+delta>0`. The interior stress is

\[
 M=a\sum_e\frac{x_ex_e^{\mathsf T}}{d_e}
    +\beta\operatorname{diag}(1/r_i)
    -\kappa\sum_i\frac{y_iy_i^{\mathsf T}}{h_i}
    =\tau ww^{\mathsf T},
\]

with

\[
 \tau\le(3a/2+\beta-\kappa)\sum_i\frac1{h_i}<0.
\]

The same positive pair coverage follows. A singleton facet foot now
forces `kappa=2a+beta`, so it is excluded. Each edge derivative in the
partial-support contradiction is multiplied by `a>=0`, while the
strictly positive radius derivative has coefficient `beta>0`.
The facet-boundary apex-row and inward-motion arguments are unchanged;
their mixed-entry expression merely multiplies the edge term by `a`.
Thus Sections 8--9 force every positive facet foot to be interior.

At the minimizing configuration `H_pl=H_cl=1`, and the assumed
supporting-plane inequality gives `aE+bR>=C`. Adding `delta R>0`
contradicts the minimum value being below `C`. The reverse implication
again follows from `H_pl<=H_cl`.
