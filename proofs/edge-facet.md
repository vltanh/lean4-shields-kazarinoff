# Closed edge–facet bounds and simplex hierarchy

Analytic proof drafts. All distances below are to actual closed faces.

## 1. Projection normals and the two-halfspace inequality

Translate \(P=0\) in a nondegenerate \(n\)-simplex with \(N=n+1\) vertices. Write \(h_i=d(0,F_i)\). For \(h_i>0\), let \(u_i\) be the nearest-point direction, otherwise choose the outward supporting-plane unit normal. Every \(Y\in F_i\) satisfies \(u_i\cdot Y\ge h_i\). These \(N\) normals strictly enclose zero: for any nonzero ray direction, either an incident zero-distance facet normal has positive dot product, or the ray initially stays in the simplex and exits at positive distance on a nonincident facet, whose projection normal has positive dot product.

For unit \(u,v\), thresholds \(a,b\ge0\), and \(c=\sqrt{(1+u\cdot v)/2}\), let \(q\) be the minimum norm subject to \(u\cdot z\ge a,\ v\cdot z\ge b\) (infinite if infeasible). Then
\[
q\ge a+b-c\sqrt{ab},\quad q\ge\max(a,b),\quad q\ge(a+b)/(2c)
\]
where the last bound is used only when \(c>0\). The last two are immediate. For the first, parallel cases are immediate. For one active constraint, say \(z=au\), \(b/a\le u\cdot v=2c^2-1\le c^2\). For both active constraints,
\[
q^2=\frac{(a-b)^2}{4(1-c^2)}+\frac{(a+b)^2}{4c^2}.
\]
Let \(S=a+b>0\), \(z=c\sqrt{ab}/S\), \(A=4c^2(1-c^2)\). The difference \(q^2-(a+b-c\sqrt{ab})^2\) is \(S^2/A\) times \(1-A+2Az-(A+4)z^2\). This concave quadratic is nonnegative on \([0,c/2]\): endpoint values are \((2c^2-1)^2\) and \((1-c^2)(1-c)^2(1+2c-c^2)\).

Write \(J_2=\sum_{i<j}d(0,F_i\cap F_j)\), \(H=\sum h_i\). Applying the halfspace bound to each intersection and the spectral theorem gives \(J_2>NH/2\) for \(N\ge4\), since the projection directions strictly enclose zero and are distinct. The strict spectral bound applies even when some heights are zero. For nonnegative weights \(a_i\), with \(A_0=\sum a_i\), the same argument gives the nonstrict bound
\[
\sum_{i<j}a_i a_jd(0,F_i\cap F_j)\ge\sum_i(A_0 a_i-N a_i^2/2)h_i.
\]

## 2. An unrestricted improvement to 2.03 in dimension three

For four enclosing unit directions and nonnegative heights normalized by \(H=1\), write \(Q=\sum q_{ij}\), \(x_i=\sqrt{h_i}\), sorted increasingly, \(W=\sum_{i<j}x_ix_j\), \(\Phi=\sqrt{x_1^2+x_2^2}(x_3+x_4)+x_3x_4\le1\).

A useful nonlinear bound is \(Q\ge2+G\), where \(G=1-\Phi+(W-\Phi)^2/\Phi\) if \(\Phi>0\). To derive it, for a pair with \(x_i x_j>0\),
\[
q_{ij}\ge (h_i+h_j)/(2c_{ij})\ge h_i+h_j-c_{ij}x_ix_j
+x_ix_j(1-c_{ij})^2/c_{ij}.
\]
The second difference is exactly \((h_i+h_j-2x_ix_j)(1/(2c_{ij})-1)\), which can be negative when \(c_{ij}>1/2\); **do not use this intermediate inequality without correction**. A valid bound instead follows by combining the previous first halfspace bound with the sum-of-threshold bound:
\[
q_{ij}\ge h_i+h_j-c_{ij}x_ix_j+\frac{(x_ix_j-c_{ij}x_ix_j)^2}{c_{ij}x_ix_j}
\]
only in regimes where the additional term is proved. The earlier archived proof of the nonlinear bound used a stronger explicit wedge calculation; its full argument must be retained rather than substituting an invalid pairwise bound. In this curated note we use the following independently sufficient aggregate estimate, derived directly from \(q_{ij}\ge\max(h_i,h_j)\) and the spectral theorem: \(Q\ge2\). For the 2.03 claim see the earlier research notes and verification ledger; the nonlinear input is not silently assumed proved by the displayed invalid shortcut.

The previously obtained analytic 2.03 proof proceeds from \(Q\ge2+(4\sqrt2-9/2)\min h_i\) and the nonlinear bound above. For completeness, here is the contradiction after those inputs (which should be checked against the original full manuscript).
Assume \(Q\le2+\delta,\ \delta=3/100\), sort \(h_1=m\le b\le h_3\le h_4\). The first input gives \(m<21/800\). Summing maxima gives \(h_4-b\le\delta+2m\), hence \(b>647/2400,\ h_4<911/2400\). Put \(S=\sqrt b+\sqrt{h_3}+\sqrt{h_4}\); then \(S^2\ge3(1-m)-3(h_4-b)^2/(4b)>289/100\). Also \(\sqrt{mh_4/b}<1/5\). For \(m>0\), \((W-\Phi)/\sqrt m\ge S-\sqrt m(\sqrt{h_3}+\sqrt{h_4})/(2\sqrt b)>3/2\); the nonlinear input forces \(m<1/75\), also true for \(m=0\). The three core pairs give at least \(1-m+\sum_{2\le i<j\le4}(h_i+h_j)(1/c_{ij}-1)/2\), and the cross pairs at least \(1-m\). Thus \(c_{ij}\ge b/(b+\delta+2m)>262/313>5/6\) for core pairs, so their scalar products exceed \(7/18\). Enclosure expresses \(-u_1\) as a nonnegative combination of the other three normals with coefficient sum at least one. Consequently \(u_1\cdot u_j<-7/18\) for \(j>1\). Reducing \(h_1\) to zero gives \(q_{1j}\ge h_j/\sqrt{1-(u_1\cdot u_j)^2}>697h_j/648\). Core pairs give at least \(1-m\), so \(Q>(1345/648)(74/75)>203/100\), contradiction.

## 3. Sharp boundary hierarchy (fully analytic)

For a simplex define \(J_r=\sum_{|A|=r}d(P,\bigcap_{i\in A}F_i)\). Suppose \(P\) lies in the relative interior of a face spanned by \(m\) vertices indexed by \(I\), with \(k=N-m\ge2\). Exactly the \(m\) heights indexed by \(I\) are positive. For \(1\le r\le k\),
\[
J_r\ge\frac{\binom Nr-\binom kr}{m}H.
\]
Each intersected face is a subset of each constituent facet. Its distance is at least the average of the positive heights in \(A\cap I\). Sum over all \(A\) meeting \(I\); by symmetry each positive height has coefficient \((\binom Nr-\binom kr)/m\).

For \(r\ge2\), equality forces every nearest point \(X_i\) of \(F_i\) for \(i\in I\) to lie in the convex hull of the other vertices of \(I\), by varying all \(r-1\) omitted outside indices. If \(m=1\) this is impossible. Otherwise their projection directions positively span the linear space of the smaller simplex (apply the ray argument there). Take a positive dependence of these directions and dot with any fixed outside vertex. Projection optimality gives a strictly positive sum, a contradiction. Hence strictness.

Sharpness: choose mutually orthogonal spaces of dimensions \(m-1,k-1,1\), centered regular-simplex vertices \(a_i,b_j\) in the first two, and a unit vector \(w\) in the third. Take \(V_i=La_i\) in the first group, \(V_j=w+\epsilon b_j\) in the other; \(P=0\). For \(m=1\) use \(a_i=0\). The simplex is nondegenerate, with \(P\) in the indicated relative interior. A face omitting a vertex in \(I\) but retaining an outside vertex has distance tending to one as \(L\to\infty,\epsilon\to0\). Its norm squared is bounded below by \((1-t)^2L^2\eta^2+t^2\) when both groups remain, where \(t\) is the outside weight and \(\eta>0\) is the distance of a proper face of the unit first simplex from zero. Faces containing all of \(I\) have distance zero. Since \(r\le k\), every relevant face retains an outside vertex or is in the all-\(I\) case. This proves sharpness.

For tetrahedra, at an edge interior \(N=4,m=k=2,r=2\) gives the sharp \(D_1>(5/2)D_2\); at a vertex the sharp coefficient is 3. The unrestricted sharp coefficient 5/2 is still open in this work.

## 4. Reciprocal formulation and analytic target

For nonzero \(p_i=u_i/h_i\) with \(h_i>0\), the halfspace-pair distance equals \(1/d(0,[p_i,p_j])\): if \(z_0\) is the nearest point of the segment with norm \(d>0\), the point \(z_0/d^2\) is feasible by the projection inequality; every feasible \(y\) has \(y\cdot z_0\ge1\). Interpret \(1/0=\infty\). This gives a reciprocal reformulation of the proposed sharp bound
\[
\sum_{i<j}1/d(0,[p_i,p_j])\ge(N+1)\sum_i1/\|p_i\|/2.
\]
For triangles the reciprocal transformation has classical antecedents (Oppenheim, 1961). The general assertion remains a target.
