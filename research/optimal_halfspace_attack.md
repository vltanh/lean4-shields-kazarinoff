# The optimal edge–face coefficient: exact halfspace reductions and barriers

Research note for PR #3. All arguments in this note are analytic. No Lean
compiler, build, tests, or CI were run. The unrestricted lower bound `5/2`
is **not proved here**.

For subsequent progress, see the [unrestricted `9/4` proof](edge_face_nine_quarters.md),
the [normal-boundary `5/2` proof](global_geometric_closure.md), and the
[remaining full-dimensional gap](global_halfspace_closure.md). The reductions
and failed certificates below are retained as earlier parts of the attack.

## 1. The precise sufficient target

Let `u₁,…,u₄` be unit vectors in a real Euclidean space, with zero in their
convex hull. Let `hᵢ ≥ 0`, `H = Σhᵢ > 0`, and define

$$
q_{ij}=\inf\{\|z\|:\langle u_i,z\rangle\ge h_i,
                           \ \langle u_j,z\rangle\ge h_j\},
\qquad Q=\sum_{i<j}q_{ij}.
$$

Empty pair intersections have distance `+∞`; assume all six distances are
finite. The desired abstract theorem is

$$
\boxed{Q\ge\tfrac52H.} \tag{A}
$$

This would imply the desired non-strict universal closed-edge/closed-face
bound by the actual nearest-face normal construction already drafted in
`SimplexGeneralProjection`, `SimplexGeneralGeometry`, and
`ShieldsFacetGeneral`. A strict geometric conclusion requires a further
equality argument; it should not be silently inferred from (A).

For the abstract problem, `5/2` is attained: take two zero-height normals
`e₁,-e₁`, and two identical normals `e₂,e₂`, each of height one, with
`e₁ ⟂ e₂`. The six distances are `0,1,1,1,1,1`, so `Q=5` and `H=2`.
This is a limiting normal configuration, not a nondegenerate tetrahedron.

## 2. Exact two-halfspace formula

For one pair write `a=hᵢ`, `b=hⱼ`, and `s=⟨uᵢ,uⱼ⟩`.

- If `s=1`, then `q=max(a,b)`.
- If `s=-1`, finiteness and nonnegative thresholds force `a=b=0`, and `q=0`.
- If `-1<s<1`, then

$$
q=\begin{cases}
a,&b\le sa,\\
b,&a\le sb,\\
\displaystyle\sqrt{\frac{a^2+b^2-2sab}{1-s^2}},
 &b>sa\text{ and }a>sb.
\end{cases} \tag{B}
$$

For the first case, `a uᵢ` is feasible and every feasible vector has norm
at least `a`; the second is symmetric. In the last case the closest point
is

$$
z=\frac{a-sb}{1-s^2}u_i+\frac{b-sa}{1-s^2}u_j.
$$

Both coefficients are positive. The two constraints hold with equality,
and for every feasible `y`, `⟨z,y-z⟩≥0`; hence `‖y‖²≥‖z‖²`.
Computing the last squared norm gives (B).

Thus (A) is a finite explicit optimization problem in six inner products
and four heights, with the Gram and enclosure constraints still essential.

## 3. The case of at most two positive heights is already sharp

Suppose only `a` and `b` may be positive. The four pairs joining these
indices to the two zero-height indices contribute at least `2a+2b`.
The positive-positive pair contributes at least `max(a,b)`; the
zero-zero pair has distance zero. Therefore, without any enclosure
assumption,

$$
Q\ge 2(a+b)+\max(a,b)
 =\tfrac52H+\tfrac12|a-b|. \tag{C}
$$

With one positive height, this reads `Q≥3H`. With two positive heights,
equality at `5H/2` first forces equal heights. Equality for their common
pair then forces their two unit normals to coincide: a norm-`a` feasible
point must be both `a uᵢ` and `a uⱼ`.

Let their common normal be `v`. Equality in the four mixed pairs forces
the two zero-height normals to have nonnegative inner product with `v`.
If the four normals enclose zero, take an enclosing relation and dot it
with `v`. The coefficients of the two positive-height normals must vanish.
The other two unit normals consequently enclose zero by themselves, so
they are antipodal. Their two nonnegative inner products with `v` must
both be zero. This recovers exactly the orthogonal limiting configuration
from section 1, up to relabeling and isometry.

In particular, an enclosing antipodal pair is settled: finite distances
force both of its heights to vanish, reducing to (C). The unresolved part
of (A) has three or four positive heights.

## 4. A finite dual-certificate proposal and its exact obstruction

A useful dual observation is

$$
q_{ij}\ge\lambda h_i+\mu h_j
\quad\text{whenever}\quad
\lambda,\mu\ge0,\quad\|\lambda u_i+\mu u_j\|\le1. \tag{D}
$$

Indeed the right side is at most `⟨λuᵢ+μuⱼ,z⟩≤‖z‖` for every feasible
`z`. To prove (A), it would suffice to choose one such dual pair for each
edge so that every height receives total coefficient at least `5/2`.

Let `αᵢ≥0`, `Σαᵢ=1`, `Σαᵢuᵢ=0`. Put
`dᵢⱼ=‖αᵢuᵢ+αⱼuⱼ‖`. Opposite pair sums have equal norms:

$$
d_{12}=d_{34},\qquad d_{13}=d_{24},\qquad d_{14}=d_{23},
\qquad d_{12}^2+d_{13}^2+d_{14}^2=\sum_i\alpha_i^2. \tag{E}
$$

For `dᵢⱼ>0`, both coefficient choices

$$
(\lambda,\mu)=\frac{(\alpha_i,\alpha_j)}{d_{ij}}
\quad\text{and}\quad
(\lambda,\mu)=\frac{(\alpha_j,\alpha_i)}{d_{ij}}
$$

are feasible in (D). The swapped vector has the same norm because the two
normals are unit. Convex combinations give a segment of feasible dual
coefficients. The pair has fixed total load `(αᵢ+αⱼ)/dᵢⱼ`, and the load
at either endpoint lies between `min(αᵢ,αⱼ)/dᵢⱼ` and
`max(αᵢ,αⱼ)/dᵢⱼ`.

For this **restricted certificate family**, distributing the pair loads
so that each vertex receives at least `5/2` is equivalent to the following
15 cut conditions, one for each nonempty subset `S` of four vertices:

$$
\sum_{\{i,j\}\subset S}\frac{\alpha_i+\alpha_j}{d_{ij}}
+\sum_{i\in S,\ j\notin S}\frac{\max(\alpha_i,\alpha_j)}{d_{ij}}
\ \ge\ \tfrac52|S|. \tag{F}
$$

To see the equivalence, first assign each endpoint its minimum load. The
remaining capacity of an edge is `|αᵢ-αⱼ|/dᵢⱼ`, freely divisible between
its endpoints. The usual finite supply-demand cut conditions give (F).

Unfortunately (F) is false, even for nondegenerate positive bases. Thus
this proposal does not reduce (A) to 15 true scalar inequalities.

### Boundary example

Take an equilateral unit triple in a plane, a fourth unit vector
perpendicular to that plane, and `α=(1/3,1/3,1/3,0)`. Every `dᵢⱼ=1/3`.
The total available coefficient load is

$$
\sum_{i<j}\frac{\alpha_i+\alpha_j}{d_{ij}}=9<10.
$$

The full-set cut already fails, regardless of how the loads are assigned.
All six pair distances are finite for finite nonnegative heights, so the
failure is not caused by an empty intersection.

### Exact full-dimensional obstruction

Let `w₁,w₂,w₃` be equilateral unit vectors in a horizontal plane. For
`0<ε<1`, set

$$
u_i=\sqrt{1-\varepsilon^2}\,w_i-\varepsilon e_3\quad(i\le3),
\qquad u_4=e_3.
$$

These form an affinely independent positive basis. Their positive
balancing coefficients are

$$
\alpha_1=\alpha_2=\alpha_3=\frac1{3(1+\varepsilon)},
\qquad \alpha_4=\frac{\varepsilon}{1+\varepsilon}.
$$

All three opposite-pair norms equal

$$
d=\frac{\sqrt{1+3\varepsilon^2}}{3(1+\varepsilon)}.
$$

The total restricted-dual capacity is consequently

$$
\frac3d=\frac{9(1+\varepsilon)}{\sqrt{1+3\varepsilon^2}}.
$$

At `ε=1/10` this is `99/√103<10`, since `99²<100·103`.
Any successful dual proof must use a larger family of pair certificates
than the original and swapped balancing coefficients.

## 5. A second insufficient relaxation

The elementary lower estimate

$$
q_{ij}\ge\max\!\left(h_i,h_j,
       \frac{h_i+h_j}{\sqrt{2+2\langle u_i,u_j\rangle}}\right) \tag{G}
$$

is true, but its sum need not reach `5H/2`.

Use the equilateral planar triple and perpendicular fourth vector from
section 4, with heights `(1,1,1,t)`, where `t=1+√2`. Each core pair has
lower bound `2`; each cross pair has lower bound
`max(1,t,(1+t)/√2)=t`. The summed relaxation divided by `H` is

$$
\frac{6+3t}{3+t}=\frac{9+3\sqrt2}{4+\sqrt2}<\frac52,
$$

because its difference from `5/2` is
`(√2-2)/(2(4+√2))<0`. The true cross distances are `√(1+t²)`, strictly
larger. This is a counterexample to summing (G), not to (A). A sufficiently
small positive tilt from section 4 preserves the strict failure of the
relaxation while giving an affinely independent positive basis.

## 6. The actual symmetric-family minimum is strictly above `5/2`

For the same planar equilateral triple and perpendicular fourth vector,
now let `t≥0` vary. Formula (B) gives

$$
\frac QH=\frac{6+3\sqrt{1+t^2}}{3+t}.
$$

Its exact minimum is

$$
c_0=\frac{18+3\sqrt6}{10}>\frac52,
\qquad
t_0=\frac{3+2\sqrt6}{5}.
$$

A direct certificate avoids relying on numerical differentiation. The
number `c₀` satisfies

$$
c_0^2+(3c_0-6)^2=9,\qquad 3c_0-6>0.
$$

Cauchy–Schwarz gives

$$
c_0t+3c_0-6\le3\sqrt{1+t^2},
$$

and therefore `6+3√(1+t²)≥c₀(3+t)` for every `t≥0`.
Equality holds precisely when `t=c₀/(3c₀-6)=t₀`. Finally
`c₀-5/2=(3√6-7)/10>0`, since `54>49`.

Thus the restricted dual method and the max relaxation both fail on a
family for which the true target is valid with an explicit strict margin.
Their failure identifies lost information rather than a false conjecture.

## 7. What remains to be proved

The unresolved assertion is (A) for arbitrary enclosing unit quadruples
with three or four positive heights. Formula (B), the Gram constraints,
and an actual nonnegative balancing relation constitute an exact analytic
formulation. The full-dimensional obstruction above shows why a proof
cannot simply sum the α/swapped-α certificates, and section 5 excludes
another tempting pairwise relaxation.

The original `2.03` lower bound remains the general bound established by
the existing source draft. The new work here does not replace it by `5/2`.
The upper obstruction `5/2`, the sharp support-two case, and the two method
obstructions are exact. They use no numerical certificate and make no
claim of literature novelty.
