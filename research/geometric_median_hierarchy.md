# Sharp face-distance hierarchy at a geometric median

Research draft, 2026-12-12. This extension is independent of Clark's supporting-plane claim and uses no exhaustive computation. Historical priority has not been established.

## Theorem

**Lean source update:** the hierarchy, regular attainment, and full converse
equality classification now have uncompiled source proofs. The converse
includes the all-coincident case, affine independence, exact affine
dimension, and strictness below dimension `N-1`. The nearest-centroid
equations handle the endpoint `m=N-1`; constant subset norms alone would
not suffice. See the [formalization proof map](higher_dimensional_formalization.md),
section 5, and `MedianEqualityDimension.lean`. No compiler or build was run.

Let V_1,...,V_N be a finite indexed family in a real Euclidean space, N>=3, and let P be a geometric median (a minimizer of sum_i ||P-V_i||). For 2<=m<=N-1, define R=sum_i ||V_i-P|| and

    E_m = sum_{|S|=m} dist(P,conv{V_i:i in S}).

All subsets are counted by their indices, not by distinct convex hulls. Then

    E_m <= [binom(N,m)/N] sqrt((N-m)/(m(N-1))) R.             (1)

The coefficient is sharp in ambient dimension at least N-1; for R>0 equality holds precisely for a regular (N-1)-simplex with P its center. The statement also includes coincident vertices and medians at vertices.

## Proof

Translate P to zero, and write r_i=||V_i||. At a geometric median, there exist vectors u_i with ||u_i||<=1, sum_i u_i=0, and u_i=V_i/r_i for r_i>0. This is the subgradient optimality condition for the convex sum of Euclidean norms. At a zero vertex the subgradient of the norm is the unit ball; changing signs of all subgradients gives the stated convention. If R=0 the result is immediate.

For any subset S of size m with no zero radius, take the convex combination with weights proportional to 1/r_i. Its norm gives

    dist(0,conv S) <= ||sum_{i in S} u_i|| / sum_{i in S}1/r_i
                    <= (sum_{i in S} r_i)/m² ||sum_{i in S} u_i||,       (2)

using AM-HM. If S contains a zero vertex, its distance is zero and (2) is still true.

Fix i with r_i>0. Let S be a uniformly random m-subset containing i; write k=m-1, L=N-1, and B=sum_j ||u_j||²<=N. Since sum u_j=0, sum_{j!=i}u_j=-u_i and ||u_i||=1. Counting single and ordered-pair inclusion probabilities yields

    E||sum_{j in S}u_j||²
      = 1 + (k/L)(B-3) + [k(k-1)/(L(L-1))](2-B).

Indeed the cross terms involving i sum to -2, the other diagonal terms sum to B-1, and the other ordered cross terms sum to 2-B. The displayed expression is nondecreasing in B because k/L - k(k-1)/(L(L-1)) >=0. Substituting B=N gives

    E||sum_{j in S}u_j||² <= m(N-m)/(N-1).

By Cauchy–Schwarz the average of the norm is at most the square root of this bound. Sum (2) over all S, exchanging the order of summation over i and S. There are binom(N-1,m-1) subsets containing each i. Therefore

    E_m <= R binom(N-1,m-1)/m² * sqrt(m(N-m)/(N-1)),
    
which is exactly (1).

For a regular simplex centered at zero, the radii agree, the unit directions have pairwise scalar product -1/(N-1), and each face centroid is the closest point on that closed face. Its distance is r sqrt((N-m)/(m(N-1))); all bounds are equalities.

For necessity assume R>0 and equality. For each i of positive radius every subset containing i must have the same positive norm of its direction sum (equality in the preceding Cauchy–Schwarz and the positive upper bound, since 2<=m<=N-1). A zero-radius vertex would give a subset containing both it and i, making (2) strict. Thus all radii are positive. Equality in AM-HM for every subset forces all radii to agree. Equality in (2) also means the centroid of each m-subset is its metric projection. If m=2, the constant pair norms give a common pairwise scalar product. If m>=3, projection optimality in the relative interior of each subset implies

    sum_{k in S\{i,j}} (u_i-u_j)·u_k = 0

for every i,j in S. For fixed i,j the sum of every (m-2)-subset of the N-2 numbers (u_i-u_j)·u_k, k distinct from i,j, vanishes. Since 1<=m-2<=N-3, exchanging one member shows all these numbers equal, and their common value must be zero. Thus for each fixed k the off-diagonal dot products u_i·u_k agree. Symmetry makes every off-diagonal entry equal, and sum u_i=0 makes it -1/(N-1). This is precisely a regular simplex. QED.

## Consequences in dimension n

With N=n+1 and D_k the sum of distances to closed k-faces of a nondegenerate n-simplex,

    D_k <= [binom(n+1,k+1)/(n+1)] sqrt((n-k)/(n(k+1))) D_0
          (1<=k<=n-1)

at its geometric median. In particular,

    D_1 <= sqrt(n(n-1)/8) D_0,
    D_0 >= n D_(n-1).

Both sharp with equality only for a regular simplex at its center. For tetrahedra D_1<=sqrt(3)/2 D_0 and D_0>=3 D_2. These are genuine special-point results; they do NOT settle arbitrary P.

## Centroid edge theorem, with variance remainder

Let P instead be the centroid of any indexed N-point family, and R=sum r_i. Write V_i-P=r_i u_i with arbitrary unit u_i for zero radii. Then sum r_i u_i=0. The edge angle-bisector bound from analytic_core.md gives

    D_1 <= sum_{i<j} sqrt(r_i r_j) sqrt((1+u_i·u_j)/2).
    
Applying Cauchy–Schwarz over all pairs and expanding the squared weighted sum gives

    D_1² <= binom(N,2) (R²-2 sum_i r_i²)/4
          = (N-1)(N-2)R²/8 - (binom(N,2)/2) sum_i (r_i-R/N)².

Here sum_{i<j}r_i r_j u_i·u_j=-(sum_i r_i²)/2 follows from the centroid identity. The ratio coefficient is sharp; for R>0 equality in the radius-independent bound forces equal radii by the variance term and then equal pairwise dot products by equality in Cauchy–Schwarz. Thus equality precisely at a regular simplex.

For centroid facet distances a simpler independent argument gives D_(n-1)<=D0/n: the centroid of the face opposite i is -V_i/n after translation. Each closest-face distance is bounded by its norm. Equality for a nondegenerate simplex forces each V_i orthogonal to differences of other vertices, hence constant off-diagonal dot products and equal radii by sum V_i=0. This simple centroid-facet estimate is not claimed novel.

## A quantitative arbitrary-point certificate (all radii positive)

Let P be arbitrary, put u_i=(V_i-P)/r_i, U=sum u_i, C=sum r_i u_i/R. For each facet omit one vertex in (2) with m=N-1. Weighted Cauchy–Schwarz gives

    H_closed <= R/(N-1) sqrt(1 + [(N-3)||U||²+2 U·C]/(N-1)).

Indeed sum_i (R-r_i)=(N-1)R, and sum_i (R-r_i)||U-u_i||²
=R[(N-1)+(N-3)||U||²+2U·C]. This certificate does not require P to be a geometric median, centroid, or circumcenter. For a tetrahedron it proves R>=2sqrt(2) H_closed whenever ||U||²+2 U·C<=3/8. Since ||C||<=1, a sufficient condition is ||U||<=sqrt(11/8)-1. Strict input gives strict output. This is a local sufficient condition, not a global solution.

A separate elementary certificate for an enclosing simplex with barycentric weights lambda_i: the point -lambda_i V_i/(1-lambda_i) belongs to the opposite closed facet (translate P=0). Thus h_i<=r_i lambda_i/(1-lambda_i). In particular max lambda_i<=1/(1+K) implies R>=K H_closed; for K=2sqrt(2) this covers a neighborhood of the centroid in every tetrahedron.

## Research significance and scope

This sharp hierarchy at a geometric median extends the edge-only distinguished-point bound from the earlier work to every face dimension and arbitrary indexed point sets. The proof uses elementary convexity and sampling identities, rather than numerical optimization. A targeted literature search for simplex face distances at geometric medians found no matching all-face hierarchy, but this is not a comprehensive novelty certificate. Related historical context is Klee K18, Kazarinoff (1957), and the weighted triangle literature. No Lean build, formal verification, or external peer review has been performed.
