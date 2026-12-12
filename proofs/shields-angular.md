# Exact angular maximum and sharp vertex–edge inequalities

Analytic proof draft, 12 December 2026. Novelty not certified.

## 1. A dimension-free spectral bound

Let \(N\ge 3\), let \(u_i\) be unit vectors with \(0\in\operatorname{conv}\{u_i\}\), and let \(C_{ii}=0\), \(C_{ij}=c_{ij}=\sqrt{(1+u_i\cdot u_j)/2}\). Then \(\lambda_{\max}(C)\le N-2\).

For an enclosing \(k\)-tuple, take \(\alpha_i\ge0\) summing to one with \(\sum\alpha_i u_i=0\). Each \(\alpha_i\le1/2\) by the triangle inequality. Thus \(\|\sum u_i\|=\|\sum(1-2\alpha_i)u_i\|\le k-2\).

For \(N=2\) the only enclosing pair is antipodal and the matrix is zero. For \(N=3\) an antipodal pair gives the eigenvalues \(0,\pm1\). Otherwise the successive circular gaps are \(2A,2B,2D\), where the half angles sum to \(\pi\); the off-diagonal entries are their cosines. The matrix \(I-C\) is positive semidefinite: its principal minors are nonnegative, and its determinant vanishes by \(\cos^2 A+\cos^2 B+\cos^2 D+2\cos A\cos B\cos D=1\).

For \(N\ge4\), maximize the fixed positive-weight energy \(E=\sum_{i<j}x_ix_j c_{ij}\) over enclosing directions in \(\mathbb R^{N-1}\). Any enclosing tuple spans dimension at most \(N-1\). Compactness gives a maximum. At a full-dimensional interior configuration simultaneously vary \(u_i(t)=(u_i+te_\ell)/\|u_i+te_\ell\|\). For \(s=u_i\cdot u_j\), \(f(s)=\sqrt{(1+s)/2}\), direct differentiation gives
\[
\sum_\ell (s')^2=2(1-s)^2(1+s),\qquad
\sum_\ell s''=2(1-s)(N-3-s),
\]
and hence
\[
\sum_\ell (f(s(t)))''=\frac{(1-s)(2N-7-s)}{4f(s)}>0.
\]
There is no antipodal pair and all pairs are distinct at such an interior configuration. This positive trace contradicts maximality.

At a boundary maximum, select a minimal enclosing subset of size \(k\le N-1\); set \(m=N-k\). Partition \(C\) into blocks \(A,B,D\) corresponding to this subset and its complement. Induction gives \(\lambda_{\max}(A)\le k-2\), \(\lambda_{\max}(D)\le m-1\). Each outside column has squared norm at most \((k+\|\sum_{i\in I}u_i\|)/2\le k-1\), so \(\|B\|\le\sqrt{m(k-1)}\). For block vectors \(a,b\), the difference between \((N-2)(\|a\|^2+\|b\|^2)\) and the resulting quadratic upper bound is \((\sqrt m\,\|a\|-\sqrt{k-1}\,\|b\|)^2\). Continuity permits zero weights; absolute values permit arbitrary signed weights.

For distinct directions and \(N\ge4\), strictness follows using a positive Perron vector (the matrix is irreducible). At an interior maximum the trace argument is strict. At a boundary maximum, if \(k\ge3\), the auxiliary sum bound is strict for the minimal distinct enclosing set; if \(k=2\), the outside block has \(m\ge2\) distinct directions and its Rayleigh bound on a positive vector is strict.

## 2. Exact fixed-weight theorem

For \(N\ge4\), sorted \(0\le x_1\le\cdots\le x_N\), in ambient dimension at least two,
\[
\max E=\sqrt{x_1^2+x_2^2}\sum_{i=3}^N x_i+\sum_{3\le i<j\le N}x_ix_j.
\]
For positive weights all extremizers have the two smallest weights on an antipodal pair and all other directions equal to one direction \(w\), with \(c_{1w}=x_1/\sqrt{x_1^2+x_2^2}\), \(c_{2w}=x_2/\sqrt{x_1^2+x_2^2}\). The displayed formula also bounds dimension one, without asserting attainability there.

**Column estimate.** For enclosing directions \(v_i\) and a unit target \(w\), the two largest angles with \(w\) sum to at least \(\pi\). If the second angle is acute, use an enclosing relation to express the negative of the first vector as a nonnegative combination of the others; the sum of the coefficients is at least one. Dot with \(w\). Consequently the two corresponding squared half-angle cosines sum to at most one. Weighted Cauchy–Schwarz gives
\[
\sum_i x_i c_{iw}\le \sqrt{x_p^2+x_q^2}+\sum_{i\ne p,q}x_i
\]
for the two smallest weights \(p,q\), since \(a+b-\sqrt{a^2+b^2}\) increases in each argument.

An antipodal pair \(p,q\) yields the candidate \(F^{pq}=\sqrt{x_p^2+x_q^2}\sum_{i\ne p,q}x_i+\sum_{i<j,\ i,j\ne p,q}x_ix_j\). The largest candidate uses the smallest weights. Indeed for \(b\le c\), writing \(S\) for the sum of remaining weights,
\[
F^{ab}-F^{ac}=c\sqrt{a^2+b^2}-b\sqrt{a^2+c^2}
+S(\sqrt{a^2+b^2}-\sqrt{a^2+c^2}+c-b)\ge0.
\]
Use squaring for the first term and the 1-Lipschitz property of the square-root expression for the second.

**Four-vector base case.** For sorted weights \(a\le b\le c,d\), the candidate minus the energy is nondecreasing separately in \(c,d\) by the column estimate, subtracting the diagonal contribution. Reduce to \((a,1,1,1)\) with \(0\le a\le1\). The maximum principle from section 1 gives either an antipodal pair (already handled) or an enclosing planar triple.

For a non-antipodal enclosing triple let its three half-angle cosines be \(x,y,z\), all positive, with \(x^2+y^2+z^2+2xyz=1\). The three half-angle vectors in \(\mathbb R^2\) have signed inner products whose product is negative. For the fourth direction projected into the plane as \((p,q)\), use a complex unit vector \(\eta\) with \(|\eta_1|^2=(1+p)/2,\ |\eta_2|^2=(1-p)/2,\ 2\Re(\eta_1\bar\eta_2)=q\). Its scalar products with the three half-angle vectors have magnitudes equal to the three couplings to the fourth direction. Align their phases and apply Cauchy–Schwarz. If the three pair-weighted cosines have sum \(L\) and minimum \(r\), the squared coupling sum is at most the sum of the squared triple weights plus \(2L-3r\). Indeed the negative product can be placed on the smallest coefficient; for the others \(p_0,q_0\ge r\),
\[
p_0\cos\phi+q_0\cos\psi-r\cos(\phi+\psi)
\le L-\tfrac32 r
\]
by \(\cos\phi+\cos\psi-\cos(\phi+\psi)\le3/2\) (complete a square in the half-sum cosine).

For equal weights, let \(z\) be the smallest cosine. Then \(0<z\le1/2\), \(x+y\le\sqrt{2(1-z)}=t\). The energy is bounded by \(z+t+\sqrt{3+2(z+t)-3z}\), which equals \(1+2\sqrt2-(\sqrt2-t)(1-t/2)\), strictly below the claimed maximum for \(z>0\).

If the enclosing triple has the three unit weights, its internal energy is at most \(3/2\) (concavity of cosine on acute triangle angles). By the equal-weight result the total is at most \(a(1+2\sqrt2)+(1-a)3/2\le1+2\sqrt{1+a^2}\). The difference decreases to zero as \(a\) increases to one.

Otherwise the triple weights are \(1,1,a\). Name the cosine joining the unit weights \(x\), and the other two \(y\ge z\). Let \(L=x+a(y+z)\), \(B=1+a^2\), \(r=\min(x,az)\). The energy is at most \(L+\sqrt{B+1+2L-3r}\).
- If \(r=az\), Cauchy–Schwarz in the quadratic form \(x^2+y^2+2zxy=1-z^2\) gives \(x+ay\le\sqrt{B-2r}\). Put \(t=\sqrt{B-2r}\). The upper bound is \(r+t+\sqrt{B+1-r+2t}\), decreasing in \(r\), by differentiating: \(1-1/t-(1+2/t)/(2\sqrt{B+1-r+2t})<0\). For \(t>1\) use \(t\le\sqrt2\), \(\sqrt{B+1-r+2t}\le1+\sqrt2\); for \(t\le1\) the sign is immediate. At zero the bound equals \(1+2\sqrt B\).
- If \(r=x\), then \(x\le1/2\), \(t=\sqrt{2(1-x)}\in[1,\sqrt2]\), and \(y+z\le t\). Bound the energy by \(1-t^2/2+at+\sqrt{1+a^2+t^2/2+2at}\). The derivative in \(a\) of the gap from \(1+2\sqrt{1+a^2}\) is nonpositive: its first term is at most \(\sqrt2\), its subtracted terms at least \(1\) and \(\sqrt2-1\). At \(a=1\) the gap is \((\sqrt2-t)(1-t/2)\). Strictness in the non-antipodal positive-weight cases follows from these inequalities.

This proves the four-vector theorem. When increasing the two larger weights from \(b\), raising an antipodal endpoint above \(b\) makes the derivative of the gap strictly positive: with \(h=\sqrt{a^2+b^2}\) it is \((a^2+d(h-b))/h>0\). Thus equality requires the two smallest weights on the antipodal pair.

**Induction.** At a boundary maximum choose a minimal enclosing set \(I\). For size two use the column bound and \(c_{ij}\le1\) outside. For size at least four use induction on \(I\) and the weighted column estimate for every outside direction. For size three, apply the four-vector theorem after adding any one outside index. Write \(\delta_I=x_p+x_q-\sqrt{x_p^2+x_q^2}\) for the two smallest weights in \(I\). The four-index deficit from the full pair-product sum is \(x_{p'}x_{q'}+\delta'(\sum_{i\in I\cup\{j\}}x_i-x_{p'}-x_{q'})\), where \(\delta'\le\delta_I\). Each remaining outside index contributes at least its weight times \(\delta'\) in deficit. This gives the candidate \(F^{p'q'}\), no greater than the smallest-pair candidate. All inequalities extend by continuity to zero weights. Equality for positive weights excludes minimal enclosing sets of size at least three by the strict four-vector estimate and induction; for an antipodal pair it requires all outside directions coincident and equality in column Cauchy–Schwarz. The construction stated at the beginning attains the formula.

## 3. Geometric consequences

For a finite list \(V_i\) enclosing \(P=0\), write \(V_i=r_i u_i\) when \(r_i>0\). The closed segment contains \((r_j V_i+r_i V_j)/(r_i+r_j)\), whose norm is \(2r_ir_j c_{ij}/(r_i+r_j)\le\sqrt{r_ir_j}c_{ij}\). Thus for arbitrary real \(a_i\),
\[
\sum_{i<j}a_i a_j d(0,[V_i,V_j])\le \frac{N-2}{2}\sum_i a_i^2 r_i.
\]
For signed weights first replace them by absolute values. Zero-radius cases follow directly: incident distances vanish, and among the other \(k\le N-1\) vertices the segment estimate with \(c_{ij}\le1\) and AM–GM gives the bound \((k-1)\sum a_i^2r_i/2\).

For a nondegenerate \(n=N-1\) simplex and \(n\ge3\), strictness for unit weights follows from distinct enclosing rays (for nonvertex \(P\)), or from strict midpoint/nearer-endpoint bounds when \(P\) is a vertex. The same strictness for arbitrary distinct finite points with unit weights follows because any equality in the radial AM–GM steps on positive couplings requires equal radii, so repeated directions would mean repeated vertices; a reducible antipodal-cluster configuration has the same obstruction. The coefficient \((n-1)/2\) is sharp: choose \(n\) top vertices \((\epsilon w_i,1)\), with centered regular-simplex \(w_i\), and one bottom vertex \((0,-\epsilon)\). Zero is interior and the ratio tends to \(\binom n2/n\).

The exact angular theorem gives the improved radius-only bound \(D_1\le B\le T(r)-\Delta\), where \(B\) is the sum of the displayed angle-bisector lengths,
\[
T(r)=\sqrt{r_1+r_2}\sum_{i=3}^N\sqrt{r_i}+\sum_{3\le i<j\le N}\sqrt{r_ir_j},\quad
\Delta=\sum_{i<j}c_{ij}\sqrt{r_ir_j}\frac{(\sqrt{r_i}-\sqrt{r_j})^2}{r_i+r_j}.
\]
Here the radii are sorted and the angular expression is used for positive radii, or interpreted by limits. In particular, \(T(r)\le(N-2)\sum r_i/2\).
