# Explicit angle regions for the sharp five-halves bound

Research proof draft, 2026-12-13. The six criteria below prove the sharp
`5/2` inequality for whole normal regions and every nonnegative height
vector. They use explicit rational pair allocations. They do not cover
every enclosing normal configuration, and the unrestricted optimum is
still unresolved.

The accompanying [Lean source](../ShieldsKazarinoff/FiveHalvesAngleCertificates.lean)
drafts the complete allocation argument and its application to actual
closed tetrahedral edges and facets. No Lean compilation, elaboration,
build, or CI was run.

## 1. The common proof

Let `u_0,...,u_3` be four unit vectors in a real inner-product space, and
write `s_ij=u_i dot u_j`. For heights `h_i>=0`, let `q_ij` be the least
norm in the two halfspaces

\[
u_i\cdot z\ge h_i,\qquad u_j\cdot z\ge h_j.
\]

If the intersection is empty, interpret the distance as infinity; the
claimed inequality is then automatic. Otherwise nonnegative coefficients
`l_ij,l_ji` satisfying

\[
l_{ij}^2+l_{ji}^2+2s_{ij}l_{ij}l_{ji}\le1
\tag{1}
\]

give the pointwise dual bound

\[
q_{ij}\ge l_{ij}h_i+l_{ji}h_j.
\tag{2}
\]

Indeed the vector `l_ij u_i+l_ji u_j` has norm at most one. Its scalar
product with every feasible point is at least the right side of (2).

Consequently, if the directed coefficients have row sums

\[
\sum_{j\ne i}l_{ij}=\frac52\quad(i=0,1,2,3),
\tag{3}
\]

then summing the six bounds proves

\[
\boxed{\sum_{i<j}q_{ij}\ge\frac52\sum_i h_i.}
\tag{4}
\]

The proof does not require enclosure, a prescribed dimension, a
stationary point, or an assumption about which halfspace constraints
are active. A pair allocation whose two coefficients sum to one always
satisfies (1), by the triangle inequality.

For a tetrahedron, take the actual nearest-closed-facet unit normals and
their distances as heights. Every point of an actual edge satisfies the
two incident facet supporting inequalities. Thus (2) holds for the
actual closed-edge distance, and (4) gives `E >= (5/2) H_cl` directly.
The normal-enclosure argument and the supporting-plane transfer are not
needed for these angle criteria.

## 2. Two incident strongly obtuse pairs

**Criterion.** If

\[
s_{01},s_{02}\le-\frac{29}{35},
\tag{5}
\]

then (4) holds. No restrictions on the other four products are needed.

Use the following directed allocations; each ordered pair lists the
coefficient at its first and second index.

| Pair | Coefficients |
|---|---|
| `01`, `02` | `(5/4,7/4)` |
| `03` | `(0,1)` |
| `12` | `(1/2,1/2)` |
| `13`, `23` | `(1/4,3/4)` |

For either distinguished pair, the squared norm is

\[
\frac{25+49+70s}{16}\le1.
\]

Every other allocation has coefficient sum one. The row sums are
`5/4+5/4`, `7/4+1/2+1/4`, `7/4+1/2+1/4`, and
`1+3/4+3/4`, all equal to `5/2`.

## 3. Two disjoint pairs

**Criterion.** If

\[
s_{01},s_{23}\le-\frac79,
\tag{6}
\]

then (4) holds. Give `(3/2,3/2)` to both distinguished pairs and
`(1/2,1/2)` to every cross pair. The distinguished squared norms are
`(9/2)(1+s)<=1`, and every row is `3/2+1/2+1/2=5/2`.

## 4. Three incident pairs

**Criterion.** If

\[
s_{01},s_{02},s_{03}\le-\frac79,
\tag{7}
\]

then (4) holds. On each pair incident to index zero use `(5/6,3/2)`;
use `(1/2,1/2)` on each remaining pair. The three distinguished squared
norms satisfy

\[
\frac{53}{18}+\frac52s\le1.
\]

The center row is `3*(5/6)=5/2`, and each other row is
`3/2+1/2+1/2=5/2`.

## 5. A path of three pairs

**Criterion.** If

\[
s_{01},s_{23}\le-\frac34,
\qquad s_{12}\le-\frac12,
\tag{8}
\]

then (4) holds. Assign `(3/2,1)` on `01`, `(1,1)` on `12`, and
`(1,3/2)` on `23`. Assign `(1/2,1/2)` on the other three pairs.
The end-pair squared norms are `13/4+3s<=1`; the middle squared norm
is `2+2s<=1`. All rows again sum to `5/2`.

These matching, star, and path allocations are instances of a simple
graph construction. For any graph on the four indices with no isolated
vertex, put `1/2+1/degree(i)` at endpoint `i` of a graph edge and put
`1/2` at either endpoint of a nongraph edge. Every row sums to `5/2`.
Checking (1) on the chosen graph edges then gives another sufficient
angle criterion. This is a construction of certificates, not a claim
that every normal configuration admits such a graph.

## 6. One pair in an all-obtuse configuration

**Criterion.** Suppose all six products are nonpositive and

\[
s_{01}\le-\frac{137}{169}.
\tag{9}
\]

Assign `(13/8,13/8)` on `01`, `(45/64,45/64)` on `23`, and on
each cross pair assign `7/16` at its endpoint in `{0,1}` and
`115/128` at its endpoint in `{2,3}`.

The distinguished squared norm is `(169/32)(1+s_01)<=1`. The
opposite pair has squared norm at most `4050/4096<1`. Each cross
pair has squared norm at most `16361/16384<1`. The row sums are

\[
\frac{13}{8}+2\frac7{16}=\frac52,
\qquad
\frac{45}{64}+2\frac{115}{128}=\frac52.
\]

This proves (4). The threshold is a sufficient rational value, not a
claim of optimality for this angle-restricted class.

## 7. An obtuse star around a nearly equilateral core

**Criterion.** Suppose

\[
s_{01},s_{02},s_{03}\le0,
\qquad
s_{12},s_{13},s_{23}\le-\frac{721}{1521}.
\tag{10}
\]

Give `(5/6,11/20)` to each pair incident to zero, and give
`(39/40,39/40)` to each core pair. A star squared norm is at most
`3589/3600<1`. A core squared norm is

\[
\frac{1521}{800}(1+s)\le1.
\]

The center receives `3*(5/6)=5/2`; each core index receives
`11/20+2*(39/40)=5/2`. This proves (4).

## 8. The earlier smallest-pivot obstruction is now covered

The exact vectors used in the previous certificate counterexample were

\[
Y_0=(0,0,1),\qquad
Y_1=(8\sqrt5/9,0,-11/9),
\]

\[
Y_2=(-4\sqrt5/9,1/20,1/9),\qquad
Y_3=(-4\sqrt5/9,-1/20,1/9).
\]

They sum to zero and span three dimensions. Put `u_i=Y_i/||Y_i||`.
The earlier construction showed that the fixed certificate based on
the unique smallest balancing weight can have total available pivot
coefficient below `5/2`. Its reciprocal sum is also below ten, so it
lies outside the proved reciprocal-cut region.

Nevertheless

\[
u_1\cdot u_2=u_1\cdot u_3
=-\frac{380}{21\sqrt{401}}<-\frac{29}{35}.
\]

The strict comparison follows from `sqrt(401)<21` and
`380*35>29*441`. Therefore Section 2 proves the sharp `5/2` bound
for this entire normal shape and every height vector. This repairs a
limitation of that particular certificate; it does not establish that
the new list covers all shapes.

## 9. Remaining scope

These results add exact regions inside and outside `R<10`. They do not
change the established global bracket

\[
\frac94<\kappa_{\mathrm{optimal}}\le\frac52.
\]

In particular, an unrestricted proof must still handle configurations
outside all the certified regions, or exclude them as counterexample
minima. The full-positive and three-positive-height stationary
classification remains open.
