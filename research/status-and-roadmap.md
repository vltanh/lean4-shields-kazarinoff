# Attribution, verification and priorities

## Literature

- Victor Klee, *Unsolved Problems in Intuitive Geometry*, K18 (1960), printed p. 50: https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=54 . (i) vertex–facet by D. K. Kazarinoff; (ii) vertex–edge by A. Shields; (iii) edge–facet by N. D. Kazarinoff and A. Shields.
- N. D. Kazarinoff, *D. K. Kazarinoff's inequality for tetrahedra*, Michigan Math. J. 4 (1957), 99–104, https://doi.org/10.1307/mmj/1028988999 . The six-page scan supplied by the repository owner was inspected. Theorem 1 assumes the circumcenter is not exterior; Theorem 2 assumes a trirectangular vertex. Lemma 1 uses supporting-plane distances via prism volumes. Page 102 explicitly identifies failure of the separate coefficient test for exterior circumcenters. Remark 1 already gives the sharp limiting duplicated-vertex right-isosceles configuration, and Remark 2 credits Shields's higher-dimensional counterexample. These are not new here.
- Jonathan Clark, *Kazarinoff's Tetrahedron Inequality: A Computer-Assisted Proof of the 1957 Conjecture on the Erdős–Mordell Inequality in Three Dimensions*, v3 (28 November 2026), https://doi.org/10.5281/zenodo.24635832 ; verifier https://github.com/215philadphia/kazarinoff-verify . Claims the supporting-plane result and the sharp higher-dimensional edge constant. The identity between face-plane distance and barycentric coordinate times altitude is not a closed-face identity. Reported 9,481,690 visited boxes, 4,740,885 terminal cells, zero failures; author describes the proof as awaiting independent review. Clark deserves credit for the supporting-plane theorem and edge constant, not merely as an implementation detail.
- Robert Spira (1971), https://doi.org/10.2307/2316475 ; M. S. Klamkin (1970), https://doi.org/10.2307/2316093 ; Mitrinović–Pečarić–Volenec (1989), *Recent Advances in Geometric Inequalities*; Ma and Xu (2001), *The Erdős–Mordell inequalities in an n-dimensional simplex*. Full independent inspection of these sources remains incomplete; do not claim historical priority before resolving this.
- Reciprocal Erdős–Mordell transformation: Oppenheim (1961), *American Mathematical Monthly* 68, 226–230, addendum 349. See Klamkin's 2002 commentary and the prior literature notes. The underlying reciprocal idea is classical.

## What is potentially new

The strongest standalone contributions are the exact weighted angular extremum (arbitrary N, all prescribed weights and positive-weight equality classification), sharp vertex–edge simplex theorem and finite-configuration matrix inequality, sharp centroid and geometric-median coefficients, codimension-two/facet comparison, and sharp boundary hierarchy. They do not require Clark. Their priority remains to be established; the weighted angular theorem is the best paper centerpiece because it controls many geometric inequalities simultaneously.

The closed-face stationary transfer is structurally different from Clark's branch-and-bound. The sharp higher-dimensional vertex–facet edge extension uses Clark's weighted planar argument and supplies endpoint-projection checks, not a new constant.

Earlier work also reported a global 2.03 edge–facet refinement and a height-dependent margin \(D_1>2D_2+1.175310447\ldots\min_i h_i\), a strict pair-halfspace gap above \(N/2\) in each fixed dimension, an exact positive-mass spectral refinement, an exact power threshold at exponent 1/2, radial concavity of distance to the convex hull of points on fixed rays (any norm), and global cone equivalence for the closed-facet problem. The recovered historical attack note contains the flatness result, opposite-edge criterion, sharp edge remainder, projection patterns, and cone reductions. Further earlier detailed proofs reside in the recovered research archive; this PR consolidates the main statements and proof drafts rather than reproducing every historical manuscript byte. The original source archive is retained in the user's ChatGPT Library.

## Verification ledger

Previous-session record, not a fresh run in this PR:
- Facet-boundary certificate: 961 leaves, reported independently checked; certificate SHA-256 fb4b8d7efd699a5dc026dd26d7aa23cc3a1b5ac15a53b3291e57409229499c24. The raw JSON, checker and analytic sharp-neighborhood proof were not uploaded before the prior environment disconnected. This is a reproducibility blocker.
- Clark verifier: reported fresh replay passed 79/80 initial regions after adding explicit interval guards for fixed-vector norms. The last region was interrupted with 1,400,000 examined boxes, zero failures, nonempty stack; author's reference total 1,712,529. Do not count the region as passed. Neither raw replay logs nor patched code were recovered for this PR.
- Original source hash reported by Clark: 5bf6d62333e61633422d96e696983fb0ccf0e098efb882cc99876f9b1a39f780. Previous-session hardened source hash: 32227fb944db0c6d63916baaeda6849cfdca312c8490a942fa5be4bb2ef859d1.
- Last region arguments (five lower/upper pairs, then width and cap): 0.25 0.375 0.4330127019 0.8660254038 0 0.5 0 0.8660254038 0 0.4330127019 1e-4 2000000000. Check both FAIL 0 and unfinished stack 0, and compare exact archived output. Exit code and volume percentage alone are not enough.
- No Lean formalization or compilation in this PR. No claim of external review.

## Remove computer assistance: analytic program

1. Close the explicit two-parameter deficit inequality in kazarinoff-transfer.md by hand, including equality. The input is a three-variable quadratic on a rectangular domain, with rational dependence on two shape ratios and a known sharp boundary. Seek a uniform analytic bound or a small symbolic active-set proof; do not replace a proof by numerical optimization.
2. Replace Clark's global shape enumeration. Kazarinoff's original lemma gives \(R\ge\sum b_i h_i\), \(b_i=\sum_{j\ne i}|V_i-V_j|^2/(2\rho H_i)\) for plane distances, with circumradius \(\rho\) and altitudes \(H_i\). The bound loses information when replacing cosines between \(V_iP\) and \(V_iO\) by 1. Retain the exact tangent identity:
\[
R-\sum b_i h_i=\sum_i\frac{|P-O|^2-(|P-V_i|-\rho)^2}{2\rho}.
\]
Each summand is nonnegative by reverse triangle inequality. A successful analytic proof must show that this combined slack offsets any deficit of the weighted coefficients, rather than requiring each coefficient individually to exceed \(2\sqrt2\) (which is false for exterior circumcenters).
3. Alternative: use the exact cone dual. For any strict positive basis \(n_i\) and \(h_i>0\), let \(g_j(h)\) be the minimum norm with \(n_i\cdot Y\ge h_i\) for \(i\ne j\). Its dual is \(g_j(h)=\max\sum_i a_i h_i\) over \(a_i\ge0,\ a_j=0,\|\sum_i a_i n_i\|\le1\). It suffices to construct one family of such row certificates with column sums at least \(2\sqrt2\), uniformly for all normals. The cone replacement theorem and separation argument in the historical note justify the exact reduction. This is a global algebraic/geometric target, not a verified certificate.
4. Independent sharp conjecture: \(D_1>(5/2)D_2\) for all tetrahedra; the edge family proves the best possible upper limit, and reciprocal wedge distances give an exact candidate inequality.
5. Extend the boundary-face hierarchy and determine sharp unrestricted vertex–facet constants for \(n\ge4\), where Clark's edge constant is a known upper bound, not a global theorem. Formalize the independent analytic results first in Lean with actual convex hull distances and explicit statement fidelity; no axiomatic stand-ins for the missing certificates.

**Publication strategy:** separate the independently analytic Shields/angular results from the Kazarinoff transfer until both computational dependencies are eliminated or fully reproducible. Do not present the entire K18 list as independently solved yet.
