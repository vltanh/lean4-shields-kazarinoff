# Sharp vertex–facet inequality on edges of arbitrary simplices

Research draft, 2026-12-12. The sharp coefficient and supporting-hyperplane theorem are due to Jonathan Clark, version 3 (DOI 10.5281/zenodo.24635832, Section 8). The contribution here is an analytic verification for actual closed faces, including all segment endpoint cases. This note does not claim the coefficient for arbitrary interior P.

For a nondegenerate n-simplex (n>=3) and P on a closed edge,

    D_0 > c(n-1) D_(n-1),
    c(lambda) = (1+(lambda/2)^(2/3))^(3/2)
              = [(lambda)^(2/3)+2^(2/3)]^(3/2)/2.

The coefficient is best possible.

## Closed-segment weighted triangle lemma

For P on AB and any third point X, lambda>=2,

    |PA|+|PB|+lambda|PX| >= c(lambda)(dist(P,[A,X])+dist(P,[B,X])).

Translate P=0 and scale ||X||=1 (if X=P the bound is immediate). Write A=-a e, B=b e, with a,b>=0 and unit e. Let mu=(lambda/2)^(2/3)>=1, C=(1+mu)^(3/2), cos psi=e·X. Prove the one-sided bound

    a+mu^(3/2)-mu cos psi >= C dist(0,[A,X]).             (1)

The analogous bound for B replaces cos psi by its negative; summing proves the lemma.

If the perpendicular foot is interior to AX, put alpha=angle PXA, theta=angle XAP, z=sin alpha. The sine rule gives a=z/sin theta, psi=alpha+theta and the segment distance z. The difference in (1) equals

    mu^(3/2)-sqrt(1+mu)(mu-1)z
     + z[1/sin(theta)+(1+mu)sin(theta)-2sqrt(1+mu)]
     - [z sin(theta)+mu cos(alpha)cos(theta)].

The middle bracket is nonnegative by AM-GM. Cauchy–Schwarz bounds the last bracket by sqrt(mu²(1-z²)+z²). The first two terms have positive sum (at z=1 positivity follows by squaring, giving mu²+mu-1>0). The difference of its square from mu²(1-z²)+z² is

    mu(mu-1)[sqrt(mu)-sqrt(1+mu)z]² >=0.

This is Clark's interior-foot argument.

If the closest point is X, projection optimality implies cos psi<=-1/a, a>=1. Hence the left side of (1) is at least a+mu^(3/2)+mu/a >=mu^(3/2)+2sqrt(mu)>C. The strict comparison follows by squaring: the difference is mu²+mu-1>0.

If the closest point is A and a>0, cos psi<=-a, a<=1. The left side is at least (1+mu)a+mu^(3/2)>C a, using mu^(3/2)+1+mu>C. With t=sqrt(mu)>=1 the square difference for that last inequality is t²(2t³-2t²+2t-1)>0. If a=0, the segment distance is zero, and (1) is trivial since mu>=1. Collinear and endpoint configurations follow by these endpoint checks or continuity. If A=P or B=P, equality in the summed lemma cannot occur: a nonzero opposite segment either has an endpoint foot (strict) or must satisfy the interior equality conditions below, which require cos psi=0 and a positive opposite endpoint radius, and then the zero-endpoint one-sided bound is strict.

For positive, noncollinear triangles equality in both one-sided bounds forces a=b=sqrt(mu) and psi=pi/2. Indeed for mu>1 the square certificate fixes z=sqrt(mu/(1+mu)); AM-GM fixes sin theta=1/sqrt(1+mu); equality in Cauchy–Schwarz yields alpha+theta=pi/2. For mu=1, AM-GM gives theta=pi/4 and Cauchy–Schwarz gives alpha=theta=pi/4. Conversely these data give equality.

## Passage to simplices and strictness

Let P on [V_1,V_2]. Only the opposite facets F_1,F_2 can have positive distances h_1,h_2. Each k>=3 gives h_1+h_2 <= dist(P,[V_2,V_k])+dist(P,[V_1,V_k]). Apply the lemma with lambda=n-1 to each k and average: the left sides average to D0.

Equality would require P the midpoint of V_1V_2 and every V_k (k>=3) at the same positive radius r in the perpendicular hyperplane through P. Write a=|PV_2|. With P=0 the closest points of [V_2,V_k] are r² V_2/(a²+r²)+a² V_k/(a²+r²). Equality in all facet bounds would make these the same unique closest point of F_1, hence force every V_k to coincide, violating nondegeneracy (there are at least two such vertices). At a vertex the planar equality conditions already fail.

## Sharpness

Take V_1=0, V_2=e_1, P=e_1/2, X=e_1/2+h e_2, and V_k=X+epsilon w_k (k>=3) for a centered regular simplex of w_k in the orthogonal (n-2)-space. This is nondegenerate for epsilon>0. Each of F_1,F_2 contains X and the perpendicular foot in the corresponding segment to X, so their closed-facet distances both equal h/[2sqrt(1/4+h²)]. All other distances vanish. As epsilon->0 the ratio tends to (1+(n-1)h)sqrt(1/4+h²)/h, minimized at (2h)^3=2/(n-1), giving c(n-1). The limiting configuration for n=3 is classical (Kazarinoff, 1957, Remark 1). For n>=4 the edge constant is strictly less than (n+1)/sqrt(2), by strict convexity of t^(3/2) or the strict power-mean comparison for unequal n-1 and 2. The counterexamples to the stronger proposed higher-dimensional coefficient are credited to Clark.

## Status

Closed-facet extension of Clark's sharp edge result, not an independent claim to his original theorem. The unrestricted higher-dimensional sharp coefficient remains open in this project.
