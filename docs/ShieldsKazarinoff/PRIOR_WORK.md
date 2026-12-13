# Prior work on simplex distance inequalities

## Formulation and attribution

For a point $P$ in a simplex, $D_k(P)$ sums distances to all closed
$k$-dimensional faces. In a tetrahedron, Victor Klee's problem K18 attributes
$D_0>2\sqrt{2}\,D_2$ to Donat K. Kazarinoff, $D_0>D_1$ to A. Shields, and
$D_1>2D_2$ to Nicholas D. Kazarinoff and Shields. Klee traces the first to
Fejes Tóth and the other conjectures to correspondence. Branko Grünbaum
reads the elementary estimate quoted in Klee's discussion as
$D_0\ge(2/3)D_1$ and cites work by Lenhard, Pech, Spira, and Mitrinović,
Pečarić, and Volenec.
[Klee, K18 and Grünbaum's commentary](https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=54),
[Fejes Tóth, *Lagerungen*](https://link.springer.com/book/10.1007/978-3-031-21800-2).

A closed face is the convex hull of its vertices. Its supporting affine
space contains it, so distance to the face is at least distance to that
affine space. Equality holds when the orthogonal foot belongs to the
face. In particular, a lower bound on the ratio of vertex distances to
supporting-plane distances leaves a separate question for closed faces.
For a point in the closed tetrahedron, the barycentric identity $r_i=w_iH_i$
gives the supporting-plane distance, with $H_i$ the altitude from vertex $i$.
[Clark, §2](https://doi.org/10.5281/zenodo.24635832).

## Vertex to facet

| Source | Result and relation to K18(i) |
|---|---|
| N. D. Kazarinoff, 1957 | Theorems 1 and 2 give the strict factor $2\sqrt{2}$ when the circumcenter belongs to the tetrahedron and when a vertex is trirectangular, respectively. The prism argument uses supporting planes. Remark 1 describes the sharp limit with a duplicated vertex at the right angle of an isosceles right triangle and $P$ at the hypotenuse midpoint. Remark 2 credits Shields with the collapsing configuration giving the higher-dimensional upper bound $(n+1)/\sqrt{2}$. [Michigan Mathematical Journal, 4, 99–104](https://doi.org/10.1307/mmj/1028988999) |
| Shklyarskii, Chentsov, and Yaglom, 1970 | The discussion on pp. 60–61 presents the limiting family and attributes the unrestricted assertion to the 1957 article. Its reference points to Kazarinoff's restricted theorems, so it supplies no independent argument covering all tetrahedra. [*Geometrical Inequalities and Maximum/Minimum Problems*](https://ikfia.ysn.ru/wp-content/uploads/2018/01/shklyarskii1970.pdf#page=62) |
| Spira, 1971 | Studies the isogonic and Erdős–Mordell points of a simplex. Clark reports that eq. (4) records the conjectural higher-dimensional factor $(n+1)/\sqrt{2}$. This comparison uses the publisher record and Clark's account. [*The Isogonic and Erdös-Mordell Points of a Simplex*](https://doi.org/10.1080/00029890.1971.11992880), [Clark, §8](https://doi.org/10.5281/zenodo.24635832) |
| Gerber, 1975 | Uses volume extremization over orthocentric simplices to bound power means of vertex and facet distances. The vertex mean involves positive powers, and the facet estimates involve negative powers or a product. These comparisons and their regular-simplex equality cases address different functionals from the sharp ratio of arithmetic sums. [Theorems 4.3 and 4.4](https://msp.org/pjm/1975/56-1/pjm-v56-n1-p09-p.pdf#page=9) |
| Ma and Xu, 2001 | The Chinese abstract states a weighted inequality between vertex distances and distances to $(n-1)$-dimensional boundary faces of an $n$-simplex, with corollaries including a higher-dimensional Child inequality. The abstract does not specify the weights, sharp constants, or whether distances are to closed facets or their supporting hyperplanes. Full text requires access through the journal platform. [National journal platform](https://coaa.istic.ac.cn/openjournal/periodicalArticle/0120100317768602), [zbMATH 0994.51008](https://zbmath.org/1723925) |
| Sándor, 2002 | The area-weighted tetrahedral inequality yields the lower bound $3A_{\min}/A_{\max}$ for the vertex-to-plane ratio. The text records $2\sqrt{2}$ as conjectural in general and discusses a multiplicative analogue. [*Geometric Theorems, Diophantine Equations, and Arithmetic Functions*, §1.7](https://fs.unm.edu/JozsefSandor2.pdf#page=28) |
| Kubatov, 2005 | Gives the factor $3$ for equal face areas using pyramid volumes, presents the collapsing right-isosceles construction, and states the unrestricted $2\sqrt{2}$ bound as a conjecture. [*Az Erdős–Mordell-egyenlőtlenség*, pp. 11–12](https://matek.fazekas.hu/images/cikkek/20050619_cikkek_kubatovantal_erdosmordell.pdf#page=12) |
| Egorov, 2005 | Item 17 states the unrestricted strict inequality with factor $2\sqrt{2}$ and attributes it to D. Kazarinoff. It gives no proof and refers readers to the 1970 collection of Shklyarskii, Chentsov, and Yaglom for proofs of the tetrahedral inequalities in the article. [*Kvant*, no. 4, pp. 32–33](https://www.mathnet.ru/eng/kvant3406) |
| Smarandache, 2009 | Formulates a polyhedral vertex-to-face distance problem using projections and records the sharp tetrahedral $2\sqrt{2}$ assertion as Kazarinoff's conjecture. [*Seven Conjectures in Geometry and Number Theory*, item 1(c)](https://arxiv.org/pdf/0903.1380) |
| *Crux Mathematicorum*, problem 3369, 2009 | The proposed factor $3$ at an enclosed circumcenter fails. The solution gives an explicit family with ratio approaching $2\sqrt{2}$ and cites Kazarinoff for sharpness on the circumcenter class. [*Crux Mathematicorum*, 35(6), pp. 406–408](https://smc.math.ca/wp-content/uploads/crux-pdfs/CRUXv35n6.pdf#page=55) |
| Gladun, 2025 | Asks for the locus of points in the ambient plane or space satisfying the corresponding inequality for a fixed triangle or tetrahedron. The locus problem allows exterior observation points. [Gladun, *The Problem of Distances Related to Erdős–Mordell and Kazarinoff Inequalities*](https://doi.org/10.13140/RG.2.2.36369.70246) |
| Clark, 28 November 2026 | Version 3 reports a computer-assisted proof of the unrestricted supporting-plane bound. The analytic edge and flat-shape cases precede interval arithmetic on the remaining compact shape domain. Theorem 8.2 gives the sharp supporting-hyperplane factor $\tfrac12((n-1)^{2/3}+2^{2/3})^{3/2}$ on edges and an upper bound on the unrestricted optimal factor in dimension $n$. Corollary 8.3 refutes the factor recorded by Spira for $n\ge4$. The preprint describes the computation as awaiting independent review. [Version 3](https://doi.org/10.5281/zenodo.24635832), [verifier and reproduction instructions](https://github.com/215philadphia/kazarinoff-verify) |

The repository's analytic argument for the plane inequality uses a
minimum enclosing ball and bounded dual vectors. Its transfer argument
compares the closed-face and plane versions by analyzing nearest-point
supports at extrema. These are the mathematical claims in the
[hand proof](../../research/unrestricted_hand_proof.md) and
[transfer proof](../../research/closed_face_transfer.md). For the
higher-dimensional edge observation theorem, the coefficient and limiting
family are Clark's. The project checks the endpoint projections required
when passing from lines to closed segments and then compares those segments
with their containing closed facets.
[Closed-facet edge argument](../../research/edge_vertex_facet.md),
[Clark, Lemma 8.1 and Theorem 8.2](https://doi.org/10.5281/zenodo.24635832).

## Vertex to edge, edge to facet, and angular bounds

| Source | Comparison |
|---|---|
| Erdős, Mordell, Barrow, and D. K. Kazarinoff | Erdős posed the planar inequality in 1935. Mordell and Barrow supplied solutions, with Barrow bounding the angle bisectors from the observation point. A bisector ends on the closed side, which makes this the closest classical antecedent to the repository's use of segment witnesses and half-angle cosines. [Anghel, historical discussion and bibliography](https://imar.ro/journals/Revue_Mathematique/pdfs/2014/4/5.pdf#page=1), [Ayme, account of Kazarinoff's proof](https://bibnum.publimath.fr/IRU/IRU98027.pdf) |
| Lenhard, 1961, and Pech, 1994 | Lenhard bounds the sum of cyclic side-line distances of visible planar polygons by $\cos(\pi/n)$ times the vertex-distance sum. Pech's Theorem 1 extends this to a space polygon and an observation point in its convex hull. The sum uses consecutive vertex pairs. The simplex vertex-to-edge sum uses every pair and closed segments. [Pech, pp. 3–6](https://mathematica-pannonica.ttk.pte.hu/articles/mp05-1/mp05-1-003-006.pdf) |
| Oppenheim, 1961, and Mordell, 1962 | Triangle inequalities involving reciprocal or multiplicative comparisons motivate the reciprocal two-halfspace formulation. Those formulations concern a triangle and its opposite side data. [Oppenheim, *The Erdös Inequality and Other Inequalities for a Triangle*](https://doi.org/10.1080/00029890.1961.11989673), [Mordell, *On Geometric Problems of Erdös and Oppenheim*](https://doi.org/10.2307/3614019) |
| Chakerian and Klamkin, 1973 | The enclosing unit-vector bound $\lVert\sum_i u_i\rVert\le N-2$ is an exact antecedent to the angular proof's auxiliary estimate. In the argument reproduced in Klamkin's Olympiad collection, a convex representation of zero with weights $a_i$ gives $a_i\le1/2$. Replacing the coefficients of the vector sum by $1-2a_i$ gives the bound by the triangle inequality. Chakerian and Klamkin apply the estimate to pairwise chord lengths. The half-angle quadratic form in this project uses $\lVert u_i+u_j\rVert/2$. [Chakerian and Klamkin](https://doi.org/10.1080/00029890.1973.11993433), [Klamkin's exposition, equation (4)](https://www.cipri.info/app/download/39132288/Fase_Internacional_1978-1986.pdf) |
| Dar and Gueron, 2001, and Gueron and Shafrir, 2005 | The weighted triangle inequality pairs vertex weights with geometric-mean weights on opposite side lines and supplies Clark's analytic tetrahedral edge case in §3. The polygon inequality concerns cyclic side terms. The weights in the project's angular energy range over every pair of enclosing directions. [Weighted triangle inequality](https://doi.org/10.1080/00029890.2001.11919738), [weighted polygon inequality](https://doi.org/10.1080/00029890.2005.11920191) |
| Klamkin, 1970, and Mitrinović, Pečarić, and Volenec, 1989 | Klee's commentary cites the monograph, whose tetrahedron chapter references Kazarinoff, Klamkin, and Spira. The accessible chapter abstract and references do not establish an exact match for either closed-edge or ridge inequality. [Klamkin](https://doi.org/10.2307/2316093), [*Inequalities for Tetrahedra*](https://doi.org/10.1007/978-94-015-7842-4_19) |
| Ghandehari and Martini, 2018 | The journal abstract reports normed-space extensions for tetrahedra and simplices and inequalities involving total edge length. Total edge length is a property of the simplex itself. K18(ii) and (iii) sum distances from an observation point. Full statements are needed to compare the normed-space facet bounds. [*On the Erdős–Mordell Inequality for Normed Planes and Spaces*](https://doi.org/10.1556/012.2018.55.2.1392) |

The project studies the half-angle quadratic form of an enclosing finite
family, including prescribed weights and signed coefficients, and
compares distances to all edges or all intersections of facet pairs.
The located polygon and weighted-triangle results do not give the stated
fixed-weight extremum or the tetrahedral closed edge-to-face factor
$203/100$. The unrestricted optimal edge-to-face factor is unresolved
in these notes. The proposed $5/2$ has a sharp boundary example.
[Angular argument](../../research/analytic_core.md),
[edge-to-facet estimates](../../research/edge_facet_refinements.md).

## Distinguished points and equality

Spira's isogonic point and Kupitz and Martini's work on the
Fermat–Torricelli point supply context for minimizing the sum of vertex
distances. Anghel's
Erdős–Mordell center maximizes a planar ratio involving side distances.
The geometric-median hierarchy here evaluates sums of distances to
closed faces of a prescribed size at a minimizer of the sum of vertex
distances. The positive-radius equality statement uses the centered
Gram matrix of a regular simplex. Pan and Zuo study vertex-distance
inequalities between two simplices, with regularity in their equality
conditions. Li, Leng, and Tang bound weighted sums of squared distances
to vertices in terms of facet areas and volume.
[Spira, 1971](https://doi.org/10.1080/00029890.1971.11992880),
[*The Fermat–Torricelli Point and Isosceles Tetrahedra*](https://doi.org/10.1007/BF01228057),
[Anghel, 2014](https://imar.ro/journals/Revue_Mathematique/pdfs/2014/4/5.pdf),
[Pan and Zuo, 2023](https://doi.org/10.1016/j.heliyon.2023.e22418),
[Li, Leng, and Tang, 2005](https://files.ele-math.com/articles/mia-08-50.pdf),
[geometric-median hierarchy](../../research/geometric_median_hierarchy.md).

## Search coverage and formal precedents

The search on 12 December 2026 followed the bibliography of K18 and
Clark's v3 preprint, searched the titles and citation variants above, and
searched for the statements by geometry, constants, and distance
convention. Targeted queries covered weighted half-angle maxima,
simplex ridge and facet sums, and median face-distance equality. Public
scholarly indexes and publisher or repository copies supplied the
sources, with the full-text limits recorded in the comparison tables.

Joshua Bald formalizes the Euclidean Erdős–Mordell inequality for any
point of a closed triangle in a real inner-product space, together with
the equilateral equality case. Its distance terms use orthogonal
projections onto side lines. Bald's preprint cites earlier Lean
formalizations for interior points in the plane. Related developments
include a proof in the taxicab plane with sharp factor $3/2$.
[Bald, October 2026](https://doi.org/10.5281/zenodo.23813098),
[Euclidean triangle Lean statements](https://github.com/jpbald93/paperh_mordell/blob/54409f637bf15abbb924063db600c9c5710660b0/ErdosMordell/Mordell.lean),
[Taxicab Erdős–Mordell](https://github.com/cozuya/taxicab-erdos-mordell).

Searches of GitHub Lean sources, Mathlib, formal-conjecture collections,
and the public Palomar index located no exact formalization of K18's
closed-face statements or the median hierarchy. Priority for the
project's exact claims remains open where a cited work's text could not
be examined. [Palomar registry](https://palomar-registry.org/).
