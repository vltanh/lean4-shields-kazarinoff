# Additional sharp simplex theorems

## 1. Distinguished points

At the centroid, \(\sum_iV_i=0\) after translation. Put \(r_i=\|V_i\|\), \(R=\sum_i r_i\). For any pair the angle-bisector upper bound is at most \(\sqrt{(r_i r_j+V_i\cdot V_j)/2}\). By Cauchy–Schwarz,
\[
D_1^2\le\binom N2\sum_{i<j}(r_i r_j+V_i\cdot V_j)/2
=\binom N2(R^2-2\sum_i r_i^2)/4.
\]
Thus \(D_1/R\le\sqrt{(N-1)(N-2)/8}\). Equality forces equal radii and equal pairwise dot products, hence the regular simplex centered at \(P\).

At a nonvertex geometric median the unit directions satisfy \(\sum_i u_i=0\). The sum of \(c_{ij}^2\) along each row is \((N-2)/2\); hence the row sum is at most \(\sqrt{(N-1)(N-2)/2}\). The angular spectral estimate and the segment estimate yield the same sharp geometric-median coefficient, with equality only for equal radii and regular-simplex directions. For a tetrahedron these are \(\sqrt3/2\).

If \(P\) is an enclosed circumcenter, the radii are equal, so the exact unweighted angular theorem gives
\[
D_1/R\le ((N-2)(N-3)/2+\sqrt2(N-2))/N.
\]
For a tetrahedron the sharp coefficient is \((1+2\sqrt2)/4\), approached by perturbing the enclosing antipodal pair and two coincident perpendicular directions into a strictly enclosing tetrahedron (for example use the normalized coordinates \((\pm1,0,-\epsilon),(0,\pm\epsilon,1)\)).

## 2. Sharp vertex–closed-facet edge bound in every dimension

Let \(P\) belong to edge \(AB\) of an \(n\)-simplex, \(n\ge3\). Then
\[
D_0>\frac12((n-1)^{2/3}+2^{2/3})^{3/2}D_{n-1}.
\]
The constant and supporting-hyperplane theorem are Clark (2026); the following endpoint checks and segment-to-closed-facet argument extend its scope.

For a triangle \(ABX\) with \(P\in AB\) and weight \(\ell\ge2\), set \(\mu=(\ell/2)^{2/3}\), \(c=(1+\mu)^{3/2}\). The desired planar inequality is
\[
|PA|+|PB|+\ell|PX|\ge c(d(P,[A,X])+d(P,[B,X])).
\]
Scale \(PX=1,\ P=0,\ A=-ae,\ B=be,\ \cos\psi=e\cdot X\). Prove the one-sided estimate \(a+\mu^{3/2}-\mu\cos\psi\ge c\,d(0,[A,X])\), then reflect \(e\) for the other side.

For an interior perpendicular foot, set \(\alpha=\angle PXA,\theta=\angle XAP,\ z=\sin\alpha\). The sine rule gives \(a=z/\sin\theta,\ \psi=\alpha+\theta\). The difference equals
\[
\mu^{3/2}-\sqrt{1+\mu}(\mu-1)z+
z(1/\sin\theta+(1+\mu)\sin\theta-2\sqrt{1+\mu})
-(z\sin\theta+\mu\cos\alpha\cos\theta).
\]
AM–GM and Cauchy–Schwarz bound this below by \(\mu^{3/2}-\sqrt{1+\mu}(\mu-1)z-\sqrt{\mu^2(1-z^2)+z^2}\). The first two terms have positive sum and the difference of squares is \(\mu(\mu-1)(\sqrt\mu-\sqrt{1+\mu}z)^2\ge0\).

If the nearest point is \(X\), then \(a\ge1,\cos\psi\le-1/a\), and the left side is at least \(\mu^{3/2}+2\sqrt\mu>c\), since the square difference is \(\mu^2+\mu-1>0\). If the nearest point is \(A\), then \(a\le1,\cos\psi\le-a\); the left side is at least \((1+\mu)a+\mu^{3/2}\ge ca\), since \(\mu^{3/2}+1+\mu>c\). Degenerate cases follow by continuity.

Apply this inequality with \(\ell=n-1\) to each other vertex \(X\), comparing the two opposite closed facets with their contained segments. Summing and dividing by \(n-1\) proves the nonstrict bound. Equality in both planar estimates requires \(PA=PB=\sqrt\mu|PX|\) and \(PX\perp AB\); equality in all comparisons with each closed facet forces the nearest points on all these segments to coincide, hence all other vertices to coincide, impossible in a nondegenerate simplex. At vertices equality is also impossible.

For sharpness take \(A=0,B=e_1,P=e_1/2,X=e_1/2+h e_2\), and let the other \(n-1\) vertices be \(X+\epsilon w_j\) for centered regular simplex \(w_j\) in the orthogonal \((n-2)\)-space. The two positive closed-facet distances equal \(h/(2\sqrt{1/4+h^2})\). The limiting ratio is \((1+(n-1)h)\sqrt{1/4+h^2}/h\), minimized at \(h=(2/(n-1))^{1/3}/2\). This gives the stated coefficient; the same limit can be approached by interior points.

## 3. General finite-configuration barycentric inequality

For \(P=0\) in the convex hull of any list of \(N\ge2\) points, let \(r_i=\|V_i\|\), \(F_i=\operatorname{conv}\{V_j:j\ne i\}\), \(h_i=d(0,F_i)\). Then
\[
\sum_i h_i/(r_i+h_i)\le1
\]
with \(0/0\) interpreted as zero. If \(\lambda_i\) are barycentric coefficients, the point \(-\lambda_iV_i/(1-\lambda_i)\) belongs to \(F_i\) for \(\lambda_i<1\), so \(h_i\le\lambda_i r_i/(1-\lambda_i)\). The summand is at most \(\lambda_i\); the exceptional vertex case is immediate. Equivalently the matrix \(\operatorname{diag}(r_i+h_i)-(\sqrt{h_i})_i(\sqrt{h_i})_i^T\) is positive semidefinite by weighted Cauchy–Schwarz. In particular,
\[
\sum_i r_ix_i^2\ge2\sum_{i<j}\sqrt{h_ih_j}x_ix_j
\]
for every real vector \(x\). This inequality alone does not imply the unrestricted sharp Kazarinoff bound.
