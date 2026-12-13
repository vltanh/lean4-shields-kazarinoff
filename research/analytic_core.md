# Analytic core: sharp angular and simplex inequalities

Research draft, 2026-12-12. No external computation is a premise of the proofs in this note. Novelty is provisional. In particular the weighted triangle inequality is classical (see Liu, J. Inequal. Appl. 2016:9, DOI 10.1186/s13660-015-0947-2).

## 1. Spectral inequality

**Lean source update:** the unrestricted spectral and vertex–edge statements,
vertex–edge sharpness in the actual simplex dimension, and closed
codimension-two versus facet inequality now have uncompiled proof scripts.
The formalization simplifies the argument below by deleting one enclosing
index and taking the trace in the actual linear span. See the
[higher-dimensional proof map](higher_dimensional_formalization.md).
The exact weighted maximum in section 2 remains a research argument.

Let N >= 2 and let unit vectors u_i in a real Euclidean space enclose zero. Set C_ii=0 and C_ij=sqrt((1+u_i·u_j)/2) for i≠j. Then

    lambda_max(C) <= N-2.

For N>=4 and pairwise distinct directions the inequality is strict.

For an enclosing set of k unit vectors, choose nonnegative alpha_i summing to one with sum alpha_i u_i=0. Each alpha_i<=1/2 by the triangle inequality. Thus ||sum u_i||=||sum (1-2alpha_i)u_i||<=k-2. The last bound is strict for a minimal enclosing subset of k>=3 distinct directions: all alpha_i are then strictly between 0 and 1/2.

For k=2 the pair is antipodal. For k=3 with an antipodal pair, the matrix has the form [[0,0,a],[0,0,b],[a,b,0]] with a²+b²=1. Otherwise the successive planar angular gaps have halves A,B,D in (0,pi/2) summing to pi; the three half-angle cosines x,y,z satisfy x²+y²+z²+2xyz=1. The matrix I-C is positive semidefinite by its principal minors, so lambda_max(C)<=1.

For N>=4, fix positive weights x_i and maximize E=sum_{i<j} x_i x_j C_ij over enclosing unit configurations in R^(N-1). This suffices since an enclosing N-tuple spans at most N-1 dimensions. Compactness gives a maximum. At a full-dimensional enclosing configuration, the condition is open and no pair is equal or antipodal. For the simultaneous perturbation u_i(t)=(u_i+t e_l)/||u_i+t e_l||, write s=u_i·u_j, f(s)=sqrt((1+s)/2). Differentiation gives

    sum_l (s')² = 2(1-s)²(1+s),
    sum_l s'' = 2(1-s)(N-3-s),
    sum_l (f(s))'' = (1-s)(2N-7-s)/(4 f(s)) > 0.

The sum of second derivatives of E is strictly positive, excluding a full-dimensional interior maximum.

At a remaining maximum, a proper minimal enclosing subset I has size k, 2<=k<N. With J its complement of size m, partition C into diagonal blocks A,D and cross block B. By induction lambda_max(A)<=k-2; lambda_max(D)<=m-1 by row sums. Every column of B has squared norm (k+w·sum_{i in I}u_i)/2<=k-1 by the auxiliary bound. Thus ||B||<=sqrt(m(k-1)). For any two blocks of a vector a,b,

    (a,b)^T C(a,b)
    <= (k-2)||a||² + 2 sqrt(m(k-1))||a||||b|| +(m-1)||b||²
    <= (N-2)(||a||²+||b||²),

the difference being (sqrt(m)||a||-sqrt(k-1)||b||)². Apply to the fixed weights at their maximum, then extend to nonnegative weights by continuity and to all real weights by replacing them by absolute values. This proves the induction. When all directions are distinct, the matrix is irreducible for N>=3, so a maximizing Perron vector is positive. The interior maximum is impossible; at a proper minimal subset with k>=3 the column bound is strict; with k=2 and N>=4, m>=2 and the D block estimate is strict on positive vectors because no two outside directions coincide. Hence strictness.

## 2. Exact weighted angular maximum

For N>=4 and ordered nonnegative x_1<=...<=x_N,

    max E = sqrt(x_1²+x_2²) sum_{i>=3} x_i + sum_{3<=i<j}x_i x_j.

The maximum is over enclosing directions in any ambient Euclidean space of dimension at least two. The bound holds in dimension one too. For positive weights equality holds precisely (up to ties and isometries) with u_2=-u_1, all u_i for i>=3 equal to w, and C_1w=x_1/sqrt(x_1²+x_2²), C_2w=x_2/sqrt(x_1²+x_2²).

Here are details of the independent analytic argument.

**Column bound.** For an enclosing subset and any target direction w, the two largest angles to w sum to at least pi. If the second angle is <pi/2, take the dot product of the enclosing relation with w and use alpha_1<=sum_{i>=2}alpha_i to deduce -cos(theta_1)>=cos(theta_2); otherwise the claim is immediate. The squares of the corresponding half-angle cosines sum to at most one. For weights a_i, the column sum is at most sum a_i minus delta(a_p,a_q), where delta(a,b)=a+b-sqrt(a²+b²) and p,q are the two smallest weights (delta is increasing). Equality is possible with an antipodal pair.

Define F_pq as the proposed maximum using pair p,q. If b<=c, replacing (a,c) by (a,b) increases F: the difference is c sqrt(a²+b²)-b sqrt(a²+c²) plus R[sqrt(a²+b²)-sqrt(a²+c²)+c-b], where R is the sum of remaining weights. Both terms are nonnegative. Thus the two smallest weights give the largest F.

**Four-direction boundary calculation.** The maximum principle in Section 1 applies to every positive fixed-weight energy. For four directions only a minimal enclosing pair or triple remains. For a triple with no antipodes, set x,y,z equal to its three half-angle cosines; then x²+y²+z²+2xyz=1. For weights p,q,r on the triple, let L be its internal weighted energy and let G be the sum of the couplings to a fourth direction of weight one. The following elementary phase bound holds:

    G² <= p²+q²+r²+2 L-3 min(pq x,qr y,rp z).

Indeed write the triple in its plane with directions (cos 2theta_i,sin 2theta_i) and half-angle vectors v_i=(cos theta_i,sin theta_i). The product of their three pairwise scalar products is negative. If the fourth direction has planar projection (A,B), choose a unit complex vector eta with |eta_1|²=(1+A)/2, |eta_2|²=(1-A)/2 and 2 Re(eta_1 conj eta_2)=B. Then |<v_i,eta>| is the corresponding half-angle cosine. Align these scalar products by unit phases and apply Cauchy–Schwarz. In the squared norm of the resulting weighted sum, put the negative cross coefficient on a smallest magnitude d (by changing signs of the half-angle vectors). For the other magnitudes e,f>=d, the phase expression is at most
e+f-2d+d[cos phi+cos psi-cos(phi+psi)]<=e+f-d/2, since the bracket is <=3/2 by completing the square in cos((phi+psi)/2). This proves the phase bound.

For unit weights, relabel z as the smallest cosine and put t=sqrt(2(1-z)), 1<=t<sqrt(2). Then x+y<=t by the triple identity and z<=1/2. The total energy is at most
z+t+sqrt(3+2(z+t)-3z)=1+sqrt(2)+(1+1/sqrt(2))t-t²/2 <=1+2sqrt(2).
The difference is (sqrt(2)-t)(1-t/2)>0. An antipodal pair gives the same bound by the column bound, with equality only when the other directions coincide perpendicular to the pair.

For arbitrary ordered weights a<=b<=c,d, the gap sqrt(a²+b²)(c+d)+cd-E is nondecreasing separately in c,d above b: its derivative is nonnegative by the weighted column bound. Thus reduce by scaling to weights (a,1,1,1), 0<a<=1. If three unit-weight directions enclose zero, their internal energy L<=3/2 by concavity of cosine on the acute triangle angles. The unweighted theorem bounds total energy by a(1+2sqrt(2))+(1-a)3/2 <=1+2sqrt(1+a²) (difference decreasing to zero at a=1). If the minimal triple has weights 1,1,a, call x the cosine on the unit pair and y>=z the others, put B=1+a², L=x+a(y+z), d=min(x,az). The phase bound gives G²<=B+1+2L-3d.

If d=az, Cauchy–Schwarz in the positive quadratic form x²+y²+2zxy gives (x+ay)²<=B-2az. Put t=sqrt(B-2d). Total energy <=d+t+sqrt(B+1-d+2t). Its derivative in d is 1-1/t-(1+2/t)/(2sqrt(B+1-d+2t))<0: for t<=1 immediate; otherwise sqrt(B+1-d+2t)<=1+sqrt(2) and 2sqrt(B+1-d+2t)(t-1)<=2<t+2. At d=0 the bound is 1+2sqrt(B).

If d=x, x is smallest and y+z<=t=sqrt(2(1-x)). Total <=1-t²/2+at+sqrt(1+a²+t²/2+2at). The difference from 1+2sqrt(1+a²) is nonincreasing in a, since t+(a+t)/sqrt(1+a²+t²/2+2at)>=1+1/(1+sqrt(2))=sqrt(2)>=2a/sqrt(1+a²). At a=1 the gap is (sqrt(2)-t)(1-t/2)>=0. Both non-antipodal triple cases are strict for positive a. If there is an antipodal pair, the weighted column bound and F_pq comparison suffice directly. For a=0 use continuity. This completes N=4.

For N>4 apply the maximum principle, then choose a proper minimal enclosing subset I of size k and outside set J. If k=2, use the column bound and C_ij<=1 on J. If k>=4, use induction inside I, the column deficit delta of its two smallest weights for every outside column, and C_ij<=1 on J. The total bound is F for that pair, at most the global F. If k=3, add one outside index to I, use the four-weight theorem on those four, and use the column bound of the original triple for each further outside index. The two smallest weights of the enlarged set are no larger than the corresponding weights of I, so its deficit is no greater. Again the total is at most the corresponding F. Sharpness is given by the antipodal construction, with zero weights handled by limits. For positive weights equality in the induction forces a minimal enclosing antipodal pair: a larger minimal enclosing subset cannot realize the induction equality configuration, and the four-weight equality configuration cannot contain a minimal non-antipodal triple. The pair must have the two smallest weights (strict pair exchange unless tied). Equality for every column and among J gives the stated directions.

## 3. Vertex–edge inequality and refinements

Translate P to zero. Write V_i=r_i u_i, r_i>0. If 0 is in the convex hull of the vertices, then the directions enclose it. The edge contains (r_j V_i+r_i V_j)/(r_i+r_j), whose norm is the internal angle-bisector length 2r_i r_j C_ij/(r_i+r_j)<=sqrt(r_i r_j) C_ij. Hence for N>=4,

    sum_{i<j} dist(P,[V_i,V_j]) <= (N-2)/2 sum_i r_i.

The stronger weighted inequality holds for any real a_i:

    sum_{i<j} a_i a_j dist(P,[V_i,V_j]) <= (N-2)/2 sum_i a_i² r_i.

Use absolute values for the left and apply Section 1 to x_i=|a_i|sqrt(r_i). Zero radii follow by continuity or by removing incident zero-distance edges.

For a nondegenerate n-simplex (N=n+1), n>=3, the inequality is strict at any nonvertex P because directions are distinct by uniqueness of affine barycentric coordinates. At a vertex, each nonincident segment distance is strictly below the mean of its endpoint radii (use nearer endpoint if unequal, midpoint otherwise). Strictness also holds for N>=4 distinct points: if two directions coincide, equality in the pair AM-GM step forces their positive radii equal, contradicting distinctness; if no two coincide use the spectral strictness. A zero radius uses the same strict segment mean argument.

The constant is sharp: take the first n vertices (epsilon w_i,1) for centered regular simplex vertices w_i in R^(n-1), and last vertex (0,-epsilon). Then P=0 is interior, D0->n and D1->choose(n,2).

Section 2 yields the sorted-radius bound

    D1 <= sqrt(r_1+r_2) sum_{i>=3}sqrt(r_i) + sum_{3<=i<j}sqrt(r_i r_j),

also valid for the angle-bisector sum. The exact AM-GM remainder to subtract is sum C_ij sqrt(r_i r_j)(sqrt(r_i)-sqrt(r_j))²/(r_i+r_j). At equal radii, every closest edge point is its midpoint, and the exact optimal ratio is (N-2)(N-3+2sqrt(2))/(2N). This equals (1+2sqrt(2))/4 for tetrahedra. The degenerate antipodal/coincident perpendicular configuration is approximated by interior nondegenerate simplices: take u_1,u_2=(±sqrt(1-eps²),-eps,0), and u_i=(0,sqrt(1-eps²),eps w_i) for i>=3 with centered regular-simplex w_i. All directions unit and enclosing with positive barycentrics.

## 4. Codimension-two versus facet distances in every dimension

Let h_i be the distance to the closed facet F_i opposite V_i of an n-simplex, N=n+1. For h_i>0 choose n_i=(X_i-P)/h_i, where X_i is the unique nearest point of F_i. For h_i=0 choose the true outward normal. Then n_i·(Y-P)>=h_i for all Y in F_i, by convex projection (or equality for a zero-distance facet).

These normals strictly enclose zero even on the boundary: for each nonzero direction v, if some zero-distance facet has outward n_i·v>0 we are done; otherwise the ray P+tv initially stays inside and eventually reaches a positive-distance facet, where n_i·v>=h_i/t>0. Thus exactly N normals in dimension n are affinely independent and distinct.

For a,b>=0 and unit n_i,n_j with half-angle cosine c, the distance q to their two threshold halfspaces is >=max(a,b,(a+b)/(2c)) for c>0, and this implies

    q >= a+b-c sqrt(ab).

Proof: assume a>=b, a>0, x=sqrt(b/a). For x<=c use q>=a. For x>=c and c<=1/2 use q>=(a+b)/(2c). For x>=c and c>1/2, the desired inequality follows from (2c-1)(1+x²)-2c²x<=0: this convex quadratic has nonpositive values at c and 1. If c=0, feasibility forces a=b=0 or the intersection is empty, so the same bound holds. If a=0=b trivial.

Every codimension-two face F_i intersect F_j lies in the two halfspaces. Summing and using the spectral theorem with x_i=sqrt(h_i) gives

    D_(n-2) >= (N-1) D_(n-1) - sum_{i<j} C_ij sqrt(h_i h_j)
             > N/2 D_(n-1),   n>=3.

The strict inequality uses distinct enclosing normals and some h_i>0. No claim that N/2 is sharp. The earlier nonlinear refinement for N=4 and 2.03 bound are additional results in the historical manuscript, not needed for the theorem proved here.

## 5. Status and source credit

These results cover Klee K18(ii),(iii) and extend them to higher dimensions. See Klee (1960), problem K18; N. D. Kazarinoff (1957), DOI 10.1307/mmj/1028988999; Liu (2016) for classical weighted triangle precedents. Historical priority of the N>=4 results remains provisional pending further checks of older sources (Klamkin, Spira, and the Mitrinovic–Pecaric–Volenec compendium). No Lean verification is claimed.
