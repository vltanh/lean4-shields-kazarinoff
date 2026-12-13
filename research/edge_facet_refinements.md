# Quantitative edge–facet inequalities and sharp boundary hierarchy

Analytic research draft, 2026-12-12. These are independent of the unrestricted supporting-plane Kazarinoff claim.

**Later improvement:** the unrestricted lower coefficient is now
[`9/4 = 2.25`](edge_face_nine_quarters.md), with a complete uncompiled
source draft in `ShieldsFacetNineQuarters.lean`. The `2.03` proof and
quantitative refinements below are retained as earlier results.

**Lean draft update:** the unrestricted `2.03` theorem now has a simpler
proof in [the Shields formalization overview](shields_formalization.md),
section 4, and in `ShieldsFacetHeight.lean` / `ShieldsFacetRefinement.lean`.
That proof uses the basic angular spectral bound and two square-root chords;
it does not need the exact weighted angular maximum or the height-remainder
optimization below. The boundary lower hierarchy now also has uncompiled
source proofs in `ShieldsFacetGeneralBoundary.lean`, including vertex
strictness and identification of positive barycentric support. Its sharpness
constructions and the additional quantitative remainder remain research
arguments. All Lean sources are uncompiled.

## 1. Stronger halfspace lower bound

Let four enclosing unit vectors u_i have thresholds h_i>=0, H=sum h_i>0. Let q_ij be the distance to the intersection u_i·z>=h_i, u_j·z>=h_j (infinity for empty intersection). Put c=sqrt((1+u_i·u_j)/2), a=h_i,b=h_j.

For 0<c<=1,

    q >= a+b-2sqrt(ab)+sqrt(ab)/c.                         (1)

When a,b>0 and both inequalities are active, set w=(a+b)/sqrt(ab)>=2. The exact least-norm distance satisfies
q/sqrt(ab)=sqrt((w²-4c²)/(4c²(1-c²))). For c<1 this function minus w is increasing in w: its derivative is w/[2c sqrt(1-c²) sqrt(w²-4c²)]-1>0, since 2c sqrt(1-c²)<=1. At w=2 its value is 1/c-2. If only the larger threshold a is active, b<=a(2c²-1); q=a and q/sqrt(ab)-w=-sqrt(b/a), minimized at the switch to the two-active case, already covered. Interchange a,b as needed. Zero thresholds use q>=max(a,b); at c=1 the inequality follows from min(a,b)<=sqrt(ab). At c=0 any finite intersection requires a=b=0. This establishes (1) including all finite cases.

Write x_i=sqrt(h_i) ordered increasingly, W=sum_{i<j}x_i x_j, Phi=sqrt(x_1²+x_2²)(x_3+x_4)+x_3 x_4, Q=sum q_ij. By (1), Cauchy–Schwarz and the exact weighted angular theorem (analytic_core.md),

    Q>=3H-2W+W²/Phi
     =2H+(H-Phi)+(W-Phi)²/Phi.                            (2)

For W=Phi=0 take the quotient to be zero; then Q>=3H by q_ij>=max(h_i,h_j). Always Phi<=H by completing squares.

## 2. Height-dependent remainder

For all four enclosing normals,

    Q>=2H+kappa_* min h_i,
    kappa_* = min_{z>=1/sqrt(2)} F(z),
    F(z)=2(1-z)²+[1/sqrt(2)+(4-2sqrt(2))z]²/[z(z+2)].

In particular kappa_0=4sqrt(2)-9/2>8/7 also works. Proof: write x=(a,b,c,d) in increasing order, p=sqrt(a²+b²), delta=a+b-p, v=ab, T=c+d,w=cd. Then Phi=pT+w, W-Phi=v+delta T, H-Phi=p²+T²-pT-3w. The excess G=(H-Phi)+(W-Phi)²/Phi in (2) decreases in w at fixed a,b,T. Replacing c,d by t=T/2 thus gives G>=(p-t)²+(v+2delta t)²/[t(2p+t)]. With z=t/p, use p²>=2a², v/p>=a/sqrt(2), delta>=(2-sqrt(2))a to obtain G>=a² F(z). For a=0 only Q>=2H is needed. For the simple lower constant,

    [F(z)-kappa_0] z(z+2)
      =2z(z-1)²(z+2)+[(4sqrt(2)-5)z-1]²/2 >=0.

Differentiation gives F'(z)=(4z^5+12z^4-36(sqrt(2)-1)z²-z-1)/(z²(z+2)²). The numerator has exactly one positive root by Descartes' rule and opposite limiting signs, and its value at 1 is negative. Thus the minimum is attained at its unique root z_*>1, giving kappa_* approximately 1.1753104471. This is the best coefficient obtained from (2) alone, not a claimed sharp geometric coefficient: all reductions are equalities at (a,a,sqrt(2)z_* a,sqrt(2)z_* a).

For actual tetrahedral projection normals the inequality is strict: for all positive heights the exact angular bound is strict on a positive basis, and for a zero height use the strict spectral result.

## 3. Unrestricted fixed improvement Q>2.03 H

Normalize H=1; assume all q finite and Q<=2+delta with delta=3/100. Relabel h_1=m<=h_2=b<=h_3<=h_4. Section 2 gives m<=delta/kappa_0<21/800. Summing q_ij>=max(h_i,h_j) gives Q>=b+2h_3+3h_4=2(1-m)+(h_4-b). Hence

    D=h_4-b<=delta+2m<33/400,
    b>647/2400, h_4<911/2400.

Indeed b>=(1-5m-2delta)/3, h_4<=(1-m+2(delta+2m))/3.

If m>0, put S=sqrt(b)+sqrt(h_3)+sqrt(h_4). The identity S²=3(1-m)-sum_{2<=i<j<=4}(sqrt(h_i)-sqrt(h_j))² implies S²>=3(1-m)-3D²/(4b)>289/100 (use 1-m>389/400,D<1/12,b>1/4). Also

    sqrt(m)(sqrt(h_3)+sqrt(h_4))/(2sqrt(b))
       <=sqrt(m h_4/b)<sqrt((21/800)(911/647))<1/5.

Writing p=sqrt(m+b), sqrt(m)+sqrt(b)-p>=sqrt(m)-m/(2sqrt(b)), we have (W-Phi)/sqrt(m)>=S-sqrt(m)(sqrt(h_3)+sqrt(h_4))/(2sqrt(b))>3/2. Because Phi<=1, (2) forces 9m/4<delta, i.e. m<1/75. This conclusion holds immediately if m=0.

The three pairs incident to index 1 contribute at least 1-m. Each core pair i,j>=2 satisfies q_ij>=(h_i+h_j)/(2c_ij). The total is at least (1-m)+sum_{core}(h_i+h_j)/(2c_ij). Subtract the baseline 2(1-m) to obtain b(1/c_ij-1)<=delta+2m for every core pair. Now b>131/450 and delta+2m<17/300, so c_ij>262/313>5/6 and u_i·u_j>7/18 for all core pairs. The core cannot enclose zero, hence -u_1=sum_{j>=2}t_j u_j with t_j>=0 and sum t_j>=1. It follows that -u_1·u_j>7/18 for every j>=2.

For s=u_1·u_j<0, relaxing the first threshold to zero yields q_1j>=h_j/sqrt(1-s²)>(697/648)h_j, using (1-t)^(-1/2)>1+t/2 at t=49/324. The remaining three pairs contribute at least h_3+2h_4>=1-m. Thus

    Q>(1345/648)(1-m)>(1345/648)(74/75)=99530/48600>203/100,

a contradiction. This proves Q>2.03H by exact analytic inequalities, not numerical certification. Apply the projection-normal construction in analytic_core.md to obtain D_1>2.03 D_2 for every point in every tetrahedron.

## 4. Sharp boundary hierarchy for closed faces in all dimensions

Let an n-simplex have N=n+1 vertices and let P be in the relative interior of a face indexed by I, with m=|I|, k=N-m>=2. Write H for the facet distance sum and J_r for the sum of distances to all codimension-r faces, 1<=r<=k. Then

    J_r >= [binom(N,r)-binom(k,r)] H/m.                    (3)

Only h_i for i in I are positive, since precisely those opposite facets fail to contain P. A codimension-r face omitting A (|A|=r) with A intersect I nonempty has distance at least the average of h_i over i in A intersect I. Sum; each i in I receives the same coefficient by symmetry, and the sum of coefficients is the number of subsets meeting I, proving (3).

Strict for r>=2: equality would require for every i in I and every K subset of I^c with |K|=r-1 that the closest point X_i of F_i belong to the face omitting {i} union K. Intersecting those faces forces X_i into the hull of the vertices in I other than i. For m=1 this is empty. Otherwise work in the linear space parallel to the face spanned by I, translating P to zero. The directions X_i/h_i are the closest-facet directions of that smaller simplex and strictly positively span its space, as in analytic_core.md. Choose positive alpha_i with sum alpha_i X_i/h_i=0. For any fixed j outside I the original projection inequalities imply (X_i/h_i)·V_j>=h_i>0. Summing with alpha_i gives a contradiction.

Sharpness: take mutually orthogonal spaces U,V and line Rw of dimensions m-1,k-1,1. Let a_i (i in I) and b_j (j outside I) be centered regular-simplex directions in U,V, respectively (use the single zero point if the corresponding size is one). Take V_i=L a_i, V_j=w+epsilon b_j, ||w||=1, P=0. These are affinely independent; P is in the relative interior of the I-face. As L->infinity and epsilon->0, every face omitting a nonempty subset of I but with at least one outside vertex left has distance tending to 1: its distance is at most sqrt(1+epsilon²), and any convex combination of bounded norm has total weight on the remaining proper subset of I tending to zero, since their convex hull has positive distance from zero before scaling by L. Thus its w-component tends to 1. Faces omitting only outside vertices contain P and have distance zero. Since r<=k, a face meeting I in its omitted set has at least one outside vertex left. H->m, and the ratio tends to (3). The case m=1 has no remaining I vertices when its sole index is omitted, and the same limit holds immediately.

For tetrahedra on edges m=2,k=2,r=2: D_1>(5/2)D_2, sharply, while the global sharp coefficient 5/2 is still open in this draft.

## 5. Reciprocal and open problems

The exact reciprocal polar-segment identity is q_ij=1/dist(0,[u_i/h_i,u_j/h_j]) for positive h_i, with infinity if the segment contains zero. If d is the positive segment distance and x is its projection point, x/d² is feasible; conversely any feasible z has z·x>=1. Thus the pair-halfspace bound is equivalent to a reciprocal distance inequality, with the classical triangle transformation credited to Oppenheim (1961), not claimed new.

The main open sharp target is Q>=(N+1)/2 H for every enclosing N-tuple; in dimension three the established universal geometric bracket for the infimum is [2.03,2.5]. A hand proof of the unrestricted Kazarinoff vertex–facet inequality remains separate. The sharp n-simplex edge vertex–facet constant (1/2)[(n-1)^(2/3)+2^(2/3)]^(3/2) is due to Clark for supporting planes; the prior manuscript supplies closed-facet endpoint checks. See the source audit and archive for further partial results. No claim of definitive novelty or formal verification.

