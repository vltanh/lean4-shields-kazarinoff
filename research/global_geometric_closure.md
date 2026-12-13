# The sharp inequality for every coplanar normal configuration

Analytic research draft, 2026-12-12. No Lean compiler, build, or numerical
certificate is used in the proofs below. The full unrestricted rank-three
normal problem remains separate.

## 1. Setup and the elementary pair certificate

Let `u₁,…,u₄` be unit vectors, let `hᵢ≥0`, and assume that zero belongs to
their convex hull. Write

\[
q_{ij}=\inf\{\|x\|:\langle u_i,x\rangle\ge h_i,
\ \langle u_j,x\rangle\ge h_j\},\qquad
Q=\sum_{i<j}q_{ij},\quad H=\sum_i h_i.
\]

We assume every pair intersection is nonempty. If one is empty the
inequality with extended distance is immediate. The distances may be
computed in the span of the normals, by orthogonal projection.

For nonnegative `a,b` with `‖a uᵢ+b uⱼ‖≤1`, Cauchy–Schwarz gives

\[
q_{ij}\ge a h_i+b h_j. \tag{1}
\]

In particular `qᵢⱼ≥max(hᵢ,hⱼ)` and
`qᵢⱼ≥(hᵢ+hⱼ)/2`.

If three unit vectors have a positive balance

\[
A u+B v+C w=0,\qquad A,B,C>0,
\]

then

\[
\|B u+A v\|=\|A u+B v\|=C.
\]

Consequently the pair `u,v` has the swapped-balance certificate

\[
q(u,v)\ge (B/C)h_u+(A/C)h_v. \tag{2}
\]

The analogous formulas hold for the other two pairs. Summing them and
using `x+1/x≥2` proves the three-normal inequality

\[
q(u,v)+q(v,w)+q(w,u)\ge2(h_u+h_v+h_w). \tag{3}
\]

## 2. Two enclosing triples give the desired four-normal theorem

Suppose that two indexed triples enclose zero strictly. After relabeling
their common indices as `1,4`, write their positive balances as

\[
A u_1+B u_2+C u_4=0,\qquad
D u_1+E u_3+F u_4=0.
\]

Use (2) on the four unshared triangle edges:

\[
\begin{aligned}
q_{12}&\ge (B/C)h_1+(A/C)h_2,\\
q_{24}&\ge (C/A)h_2+(B/A)h_4,\\
q_{13}&\ge (E/F)h_1+(D/F)h_3,\\
q_{34}&\ge (F/D)h_3+(E/D)h_4.
\end{aligned}
\]

For their common pair, average the two valid certificates:

\[
q_{14}\ge\tfrac12(C/B+F/E)h_1
             +\tfrac12(A/B+D/E)h_4.
\]

For the remaining pair use `q₂₃≥(h₂+h₃)/2`.

The resulting coefficient at index `2` is
`A/C+C/A+1/2≥5/2`; the same conclusion holds at index `3`.
The coefficient at index `1` is

\[
\frac BC+\frac EF+\frac C{2B}+\frac F{2E}
\ge2\sqrt2,
\]

by applying `x+1/(2x)≥√2` separately to `x=B/C` and `x=E/F`.
The coefficient at index `4` has the same form. Thus

\[
\boxed{
Q\ge\frac52H+\left(2\sqrt2-\frac52\right)(h_1+h_4).
} \tag{4}
\]

This proof uses six explicit pair certificates. There is no enumeration or
optimization oracle. Since `2√2>5/2`, the conclusion is strict whenever
one of the common-index heights is positive.

## 3. Every coplanar enclosing quadruple is covered

Assume the normal span has dimension at most two.

If an antipodal pair occurs, its two nonnegative heights must both be zero:
otherwise its two halfspaces have empty intersection. If the remaining
heights are `a,b`, the four mixed pairs contribute at least `2a+2b`, while
their common pair contributes at least `max(a,b)`. Hence

\[
Q\ge\frac52(a+b)+\frac12|a-b|. \tag{5}
\]

Now assume there is no antipodal pair. The normal span must be a plane,
and zero is in the interior of the convex hull. Indeed, if zero lay on a
supporting line of that hull, the unit vectors lying on the line would
have to include both antipodal endpoints to enclose zero.

If there are exactly three distinct directions, their triangle strictly
contains zero. One direction occurs twice among the four indices, so
omitting either occurrence gives two distinct indexed triples with positive
balances. Formula (4) applies.

If all four directions are distinct, they are the vertices of a strictly
convex quadrilateral on the unit circle. Triangulate the quadrilateral by
each of its two diagonals. Zero lies strictly in one triangle of each
triangulation: it cannot lie on either diagonal, since a chord through
the circle center has antipodal endpoints. The selected triangles are
distinct and share two vertices. Again (4) applies.

This proves the complete planar theorem:

\[
\boxed{\dim\operatorname{span}\{u_1,u_2,u_3,u_4\}\le2
\quad\Longrightarrow\quad Q\ge\frac52H.} \tag{6}
\]

## 4. Equality classification in the planar theorem

Suppose `H>0`. If there is no antipodal pair and the two common-index
heights from (4) have positive sum, inequality (6) is strict.
If those two heights are zero, only two heights can remain positive.
Equality in the elementary support-two estimate (5), which does not
require antipodality for the estimate itself, forces the positive heights
to be equal and their two normals to coincide. Equality in the four mixed
pairs then forces each zero-height normal to have nonnegative inner product
with this common positive-height normal. Taking the inner product of an
enclosing relation with the latter forces the positive-height coefficients
to vanish, and the two remaining normals must be antipodal. This contradicts
the present no-antipodal assumption.

Thus equality can occur only in the antipodal case. The same argument
identifies it completely: up to relabeling and isometry,

\[
u_1=e_1,\quad u_2=-e_1,\quad u_3=u_4=e_2,
\qquad h_1=h_2=0,\quad h_3=h_4=a>0,
\]

with `e₁⊥e₂`. Conversely this configuration has pair distances
`0,a,a,a,a,a`, and so attains `Q=5a=(5/2)H`.

## 5. An enclosing planar triple and a perpendicular fourth normal

There is also a rank-three family that follows from (3). Suppose that
`u₁,u₂,u₃` enclose zero in a plane and that `u₄` is perpendicular to the
plane. Put `S=h₁+h₂+h₃` and `t=h₄`. Formula (3) and the exact orthogonal
pair formula give

\[
Q\ge2S+\sum_{i=1}^3\sqrt{h_i^2+t^2}
\ge2S+\sqrt{S^2+9t^2}. \tag{7}
\]

The last step is the triangle inequality for the vectors `(hᵢ,t)`.
Define

\[
c_0=\frac{18+3\sqrt6}{10}>\frac52.
\]

The identity
`(c₀−2)²+c₀²/9=1` and Cauchy–Schwarz imply

\[
(c_0-2)S+c_0t\le\sqrt{S^2+9t^2}.
\]

Combining this with (7) proves the uniform bound

\[
\boxed{Q\ge c_0 H>\frac52H\quad(H>0).} \tag{8}
\]

This covers arbitrary heights and arbitrary enclosing triples, not only
an equilateral triple with equal heights. Its constant is attained by an
equilateral triple with equal heights and the previously recorded optimal
ratio between the fourth height and a core height. Antipodal core pairs
are covered by their necessary zero-height conditions and (3), or directly
by (5).

## 6. An arbitrary fourth normal when the core balance is sufficiently uneven

Suppose again that three normals have a positive balance
`β₁u₁+β₂u₂+β₃u₃=0`, but now allow the fourth normal to be arbitrary.
The swapped core certificate from (2) gives coefficient

\[
L_i=\frac{\beta_j}{\beta_k}+\frac{\beta_k}{\beta_j}\ge2
\]

to height `hᵢ`. Set `δᵢ=max(0,5/2−Lᵢ)`, so `0≤δᵢ≤1/2`.
The simple star certificates

\[
q_{i4}\ge\delta_i h_i+(1-\delta_i)h_4
\]

are valid by the triangle inequality
`‖δᵢuᵢ+(1−δᵢ)u₄‖≤1`. Thus

\[
\boxed{\sum_i\delta_i\le\frac12
\quad\Longrightarrow\quad Q\ge\frac52H.} \tag{9}
\]

This condition is independent of all four heights and of the direction of
the fourth normal. In particular it holds whenever, after ordering the
positive balancing coefficients as `a≤b≤c`, one has `b≥2a`. Indeed the
coefficients belonging to `b` and `c` then have `L≥5/2`, leaving at most
one nonzero deficit, which is at most `1/2`.

The following sections close the residual cases as well. The algebraic
certificate is printed in full: all its numerical entries are exact
integers, and the proof requires only the displayed polynomial identities
and their nonnegative coefficients.

## 7. The enclosing-triangle star lemma

**Lemma.** Suppose three unit vectors have a positive balance
`a u₁+b u₂+c u₃=0`, with a nondegenerate normal triangle. Let

\[
\delta_i=\max\left(0,\frac52-\frac{\beta_j}{\beta_k}
                                  -\frac{\beta_k}{\beta_j}\right),
\qquad (\beta_1,\beta_2,\beta_3)=(a,b,c).
\]

For every vector `p` of norm at most one in their plane, put
`sᵢ=⟨uᵢ,p⟩`. Then

\[
\sum_{i=1}^3
\left[\sqrt{1-\delta_i^2+\delta_i^2s_i^2}-\delta_i s_i\right]
\ge\frac52. \tag{10}
\]

Here is a finite algebraic proof. Since `0≤δᵢ≤1/2`, for
`x=δᵢ²(1−sᵢ²)∈[0,1/4]` we have

\[
\sqrt{1-x}\ge1-\frac23x,
\]

as follows by squaring: the difference is `x(3−4x)/9≥0`. It therefore
suffices to prove

\[
\sum_i\left[\delta_i s_i+
              \frac23\delta_i^2(1-s_i^2)\right]\le\frac12. \tag{11}
\]

Set

\[
D=\frac23\sum_i\delta_i^2,\quad
\Delta=\frac12-D\ge0,\quad
v=\sum_i\delta_i u_i,\quad
A=\frac23\sum_i\delta_i^2u_i u_i^{\mathsf T}.
\]

The left side of (11) is `D+v·p−pᵀAp`. We will prove that the following
symmetric matrix, acting on the two-dimensional normal plane and one
additional scalar coordinate, is positive semidefinite:

\[
M=\begin{pmatrix}
 A+\frac\Delta4 I&-\frac12v\\
 -\frac12v^{\mathsf T}&\frac{3\Delta}4
\end{pmatrix}. \tag{12}
\]

Indeed, evaluating its quadratic form at `(p,1)` then gives

\[
v\cdot p-p^{\mathsf T}Ap
\le\frac\Delta4\|p\|^2+\frac{3\Delta}4\le\Delta,
\]

which proves (11).

If at most one deficit is positive, (10) already follows directly from
`μᵢ≥1−δᵢ` and `Σδᵢ≤1/2`; no matrix certificate is needed. Relabel the
balancing coefficients as `a≤b≤c`. This disposes of `b≥2a`. For the
remaining cases `b≤2a`, the polynomial certificate below proves (12).

If `Δ=0`, all three deficits equal `1/2`, so `a=b=c` and `v=0`; (12) is
immediate. If `Δ>0`, the leading two-dimensional block of `M` is positive
definite. Thus it suffices to prove its determinant is nonnegative, by the
Schur complement.

## 8. Exact determinant polynomial

Define the following homogeneous polynomials. In the three-deficit case
`c≤2a`, use

\[
\ell_1=5bc-2b^2-2c^2,\quad
\ell_2=5ac-2a^2-2c^2,\quad
\ell_3=5ab-2a^2-2b^2.
\]

In the two-deficit case `b≤2a≤c`, use the same `ℓ₁,ℓ₃` but set `ℓ₂=0`.
Then, in either case,

\[
L=2abc>0,\qquad \delta_i=\frac{\beta_i\ell_i}{L}.
\]

Put

\[
\begin{aligned}
J&=2a^2b^2+2a^2c^2+2b^2c^2-a^4-b^4-c^4,\\
R&=\sum_i\beta_i^2\ell_i^2,\qquad Z_0=3L^2-4R,\\
V&=R+\sum_{i<j}\ell_i\ell_j
                (\beta_k^2-\beta_i^2-\beta_j^2),\\
T_i&=\beta_i^2\ell_i+
 \frac12\sum_{j\ne i}\ell_j
                (\beta_k^2-\beta_i^2-\beta_j^2),\\
W&=\sum_i\ell_i^2T_i^2,\qquad
B=\frac J4\sum_{i<j}\ell_i^2\ell_j^2.
\end{aligned}
\]

In each pair term, `k` is the remaining index from `{1,2,3}`. Define

\[
\boxed{
P=Z_0(256B+16Z_0R+Z_0^2)
 -48L^2\bigl[(16R+Z_0)V-16W\bigr].
} \tag{13}
\]

This is a homogeneous polynomial of degree 18. Direct two-dimensional
matrix algebra gives

\[
\det M=\frac{P}{4608L^6}. \tag{14}
\]

For clarity, this identity can be derived without expanding the large
polynomial. Set `v₀=Σβᵢℓᵢuᵢ` and
`B₀=Σβᵢ²ℓᵢ²uᵢuᵢᵀ`. The balance relation gives

\[
\|v_0\|^2=V,\quad
\operatorname{tr}B_0=R,\quad
\det B_0=B,\quad v_0^{\mathsf T}B_0v_0=W.
\]

Here `βᵢβⱼ⟨uᵢ,uⱼ⟩=(βₖ²−βᵢ²−βⱼ²)/2`, and
`βᵢ²βⱼ²(1−⟨uᵢ,uⱼ⟩²)=J/4`. Also

\[
A+\frac\Delta4I=\frac{16B_0+Z_0I}{24L^2},\qquad
v=\frac{v_0}{L},\qquad \Delta=\frac{Z_0}{6L^2}.
\]

Substituting these into the `2×2` Schur-complement determinant yields (14).

## 9. Positive polynomial identities

The two relevant parameter regions are simplicial cones.

- For `a≤b≤c≤2a`, set `X=b−a`, `Y=c−b`, `Z=2a−c`. Then
  `(a,b,c)=(X+Y+Z,2X+Y+Z,2X+2Y+Z)`.
- For `a≤b≤2a≤c≤a+b`, set `X=a+b−c`, `Y=c−2a`, `Z=2a−b`. Then
  `(a,b,c)=(X+Y+Z,2X+2Y+Z,2X+3Y+2Z)`.

All three new variables are nonnegative. Let `P₃(X,Y,Z)` and
`P₂(X,Y,Z)` denote (13) after the respective substitutions and deficit
choices. They have the exact identities

\[
\begin{aligned}
P_3(X,Y,Z)&=4096XY(X+Y)^2K(X,Y)+512Z R_3(X,Y,Z),\\
P_2(X,Y,Z)&=4096XZ(X+Z)^2K(X,Z)+64Y R_2(X,Y,Z).
\end{aligned} \tag{15}
\]

The polynomial `K` is homogeneous of degree 14. Its coefficients in
**descending powers of the first variable** are

```text
[1152, 7680, 15408, -8652, -75808, -66292, 176324, 546849,
 717572, 566147, 290714, 98358, 21204, 2640, 144]
```

Although three of these coefficients are negative, `K` is nonnegative
throughout the nonnegative quadrant. Split at its two variables being
equal. The following two coefficient lists, with the same descending-power
convention, give exact identities; every coefficient is positive:

`K(X+Y,Y)`:

```text
[1152, 23808, 220080, 1194612, 4195580, 9887032, 15711332, 16954489, 14872483, 19169520, 32511104, 40200483, 30353581, 12728664, 2293440]
```

`K(X,X+Y)`:

```text
[2293440, 19379496, 73583989, 166018857, 248977673, 263174895, 202699135, 115830553, 49450187, 15723745, 3671300, 611142, 68628, 4656, 144]
```

Thus, if `X≥Y`, write `X=Y+W` and use the first identity; if `Y≥X`,
write `Y=X+W` and use the second, with `W≥0`.

For completeness, the remaining positive polynomials in (15) are specified
by the following coefficient rows. A row `k : g ; [c₀,…,c_d]` represents
`g Σᵢ cᵢ U^(d−i) V^i`, of degree `d=17−k`.

For `R₃`, multiply row `k` by `Z^k` and use `(U,V)=(X,Y)`.
For `R₂`, multiply row `k` by `Y^k` and use `(U,V)=(X,Z)`.
Rows not printed are zero. All displayed coefficients are nonnegative.
Expanding these rows verifies (15) directly from (13).

**Rows for `R3`:**

```text
0: 8; [2304, 40512, 279000, 1065072, 2648802, 4959382, 8269213, 13375456, 19347901, 22306610, 19306301, 12257168, 5630309, 1835076, 409314, 58356, 4632, 144]
1: 2; [83712, 1279392, 8327760, 31649824, 81549441, 158595872, 252411994, 339677368, 378452975, 334240504, 225291664, 112670924, 40711806, 10252828, 1693680, 163104, 6816]
2: 2; [406464, 5599104, 33787184, 121446212, 299481565, 553835834, 810392304, 953604076, 889964483, 641151438, 346531282, 136468892, 37742206, 6913300, 749592, 36192]
3: 1; [2550624, 31484368, 173466638, 577421074, 1328074677, 2276482681, 3017934797, 3112263202, 2460858845, 1456968043, 627707277, 189635140, 37919126, 4497112, 239076]
4: 2; [2726000, 30171070, 151128541, 462203837, 980054563, 1535421587, 1820772154, 1630251890, 1082670124, 519229670, 173289655, 37983932, 4903307, 282358]
5: 2; [4150690, 41260655, 187519430, 524010310, 1014433491, 1433054248, 1496563954, 1143630628, 624344844, 234760948, 57350282, 8156210, 511330]
6: 2; [4673290, 41660701, 171042157, 433410365, 756982888, 948622442, 854835646, 543373634, 235189165, 65383103, 10453619, 726890]
7: 1; [7978803, 63415803, 233338459, 530361868, 823120877, 896408755, 678234665, 345102934, 111462727, 20463123, 1613931]
8: 2; [2613532, 18334364, 59766809, 120149487, 162572419, 149796539, 91530999, 35053090, 7538587, 688526]
9: 2; [1314694, 8024913, 22834528, 39904982, 45944683, 34504136, 16015144, 4117878, 444022]
10: 2; [502934, 2620651, 6391525, 9506927, 9009205, 5200745, 1637519, 212890]
11: 2; [143397, 621603, 1271110, 1566457, 1160272, 461625, 74367]
12: 4; [14724, 51188, 85515, 84060, 44131, 9174]
13: 4; [2054, 5413, 7197, 5278, 1514]
14: 12; [58, 105, 111, 50]
15: 27; [1, 1, 1]
```

**Rows for `R2`:**

```text
0: 64; [0, 30144, 280416, 1156488, 2924476, 5764270, 11142574, 21264711, 33923192, 40694881, 35505398, 22305951, 9983436, 3112561, 646008, 81498, 5076, 72]
1: 16; [6144, 1478400, 13664448, 59800800, 169810160, 368441312, 664148381, 996822954, 1193395571, 1091524182, 739884635, 362717114, 124939845, 28897686, 4134240, 308136, 7320]
2: 16; [113664, 11126400, 98142816, 424617696, 1197114112, 2494617580, 4054546744, 5171242890, 5080155803, 3746180653, 2017861760, 768969372, 198072975, 31934221, 2769078, 87180]
3: 4; [3932160, 229277568, 1885994880, 7780957968, 20780310180, 39927215216, 57597320662, 62851035480, 51283200609, 30612408804, 12965575402, 3726340620, 675447333, 67148000, 2585166]
4: 4; [21104640, 857860416, 6481093824, 24912801048, 61353998268, 106189086122, 133950810760, 123970747629, 83226613029, 39522301174, 12736602706, 2598292657, 294105765, 13357578]
5: 1; [314701824, 9668595456, 66289364544, 233167823712, 518875725768, 793486577720, 860319941233, 663543129114, 358184265975, 130553864980, 30106394359, 3874174762, 204064137]
6: 2; [431967744, 10495464000, 64579652448, 204479685888, 403514140140, 534486034486, 487395792713, 304974574899, 127377436010, 33473701816, 4910784921, 297917943]
7: 1; [1806411264, 35608324992, 194335186176, 544654029888, 934199085276, 1047014316800, 779959377235, 380236065300, 115282846306, 19415779892, 1356244731]
8: 4; [733480320, 11884223328, 56753686128, 138142529520, 201121474608, 185045006901, 108001372843, 38446263844, 7518390142, 607733604]
9: 1; [3739991424, 50004050304, 205522993968, 424539210048, 508864882436, 368363109784, 157756238247, 36420466290, 3440904819]
10: 2; [1876722624, 20626142112, 71428329072, 121492513344, 114877370780, 61249168794, 17088723889, 1916448363]
11: 1; [2955226944, 26386627968, 74809479504, 100417062144, 70107184436, 24438002800, 3326926893]
12: 12; [150487680, 1068419056, 2379468352, 2359668264, 1079670864, 184281891]
13: 12; [69956240, 381070880, 624679884, 406288424, 91247063]
14: 96; [2989124, 11758078, 12604247, 4027460]
15: 48; [1417028, 3588688, 1885625]
16: 576; [17340, 21253]
17: 684480; [1]
```

Equations (15), together with the nonnegative rows and the two positive
expansions of `K`, prove `P≥0` in both deficit regimes. Equation (14) proves
(12), which proves (11) and then the star lemma (10). This completes the
algebraic proof for every positive balancing triangle.

## 10. Complete closure of the normal-enclosure boundary

For a fourth unit normal in any ambient Euclidean space, orthogonally
project it to the plane of an enclosing triple. This projection has norm
at most one, and its scalar products with the three core normals are
unchanged. Apply (10) and the star certificates

\[
q_{i4}\ge\delta_i h_i+\mu_i h_4,
\qquad
\mu_i=-\delta_i s_i+\sqrt{1-\delta_i^2+\delta_i^2s_i^2}.
\]

Their coefficient vector has norm exactly one. Adding the swapped core
certificates gives coefficient at least `Lᵢ+δᵢ≥5/2` on every core height,
and coefficient `Σμᵢ≥5/2` on the fourth height. Therefore

\[
\boxed{0\in\operatorname{conv}\{u_1,u_2,u_3\}
\quad\Longrightarrow\quad Q\ge\frac52H.} \tag{16}
\]

An antipodal core pair is covered separately by (5), so no strict
nondegeneracy assumption on that enclosing triple is needed in (16).
Together with the planar result, this settles **every configuration for
which zero is on the boundary of the convex hull of the four normals**.
Only full-rank configurations with zero strictly inside that normal
convex hull remain for the unrestricted abstract theorem.

For a nondegenerate enclosing core triangle and a fourth normal outside its
plane, (16) is strict when `H>0`. If `h₄>0`, at least one deficit is positive,
because the ordered triangle sides obey `c<a+b≤2b`, whence
`b/c+c/b<5/2`. Its scalar product satisfies `|sᵢ|<1`, and the square-root
chord comparison is strict. If `h₄=0`, a positive core height gives
`qᵢ₄≥hᵢ>δᵢhᵢ`, again strict.

All algebraic identities above are explicitly displayed, so the argument
has no unreported numerical certificate. Symbolic computation was used to
discover and expand them; no program or computed assertion is a premise of
the proof. This remains an analytic research draft requiring independent
review, and it is not a Lean-verified result.
