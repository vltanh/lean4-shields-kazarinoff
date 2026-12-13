# The unrestricted closed-face Kazarinoff inequality: global attack

**Analytic research draft, 12 December 2026.**

The unrestricted inequality remains unproved. This continuation proves several global results and reduces the remaining problem to an explicit compact region and a small number of stationary projection patterns. None of the theorems below depends on a numerical search or on the claimed supporting-plane computer certificate. Historical priority is not asserted.

## Target and notation

For a nondegenerate tetrahedron \(T=V_1V_2V_3V_4\), a point \(P\in T\), and the actual closed triangular facets \(F_i\), put
\[
R(P)=\sum_{i=1}^4 |P-V_i|,\qquad
H(P)=\sum_{i=1}^4 d(P,F_i),\qquad K=2\sqrt2.
\]
The target is
\[
\boxed{R(P)>K H(P).}
\]
Distances to the supporting planes cannot be substituted for the closed-facet distances in this statement.

## What this continuation proves

| Result | Scope |
|---|---|
| \(R\ge K H\), with complete equality classification | Every coplanar four-point configuration containing \(P\), including repetitions |
| \(R(Q)-K H(Q)\ge |CD|^2/[2(|QC|+|QD|)]\) | Every \(Q\in[AB]\); the coefficient \(1/2\) is sharp |
| \(R(P)>K H(P)\) for every \(P\in T\) | Any tetrahedron with an opposite-edge ratio at least \(1+K\) |
| \(R(P)>K H(P)\) for every \(P\in T\) | Any nondegenerate tetrahedron with \(\operatorname{Vol}(T)/\operatorname{diam}(T)^3\le10^{-8}\) |
| Only three projection support patterns at full interior stationary points | All facet feet interior; one edge foot; or two edge feet with omissions forming a directed path |
| Further strict inequalities for points inside a facet | Two proved regions of the explicit face certificate, described in Part IV |

The sufficient opposite-edge and volume thresholds are not claimed optimal. The quantitative edge remainder is sharp.

## The exact remaining global region

Let \(D=\operatorname{diam}(T)\). Any counterexample must satisfy
\[
\frac{\operatorname{Vol}(T)}{D^3}>10^{-8},
\qquad
\frac1{1+2\sqrt2}
<
\frac{|AB|}{|CD|}
<
1+2\sqrt2
\]
for all three pairs of opposite edges.

After setting \(P=0\) and \(D=1\), all vertices lie in the unit ball. The closure of this remaining region is compact and contains only nondegenerate tetrahedra. This removes every degenerating tetrahedron as an unresolved obstruction. It does not supply the inequalities needed inside the remaining compact region.

At a maximizing configuration for \(H/R\), an interior point must satisfy the stationary classification in Part III. A point in a facet interior must satisfy the remaining conditions in Part IV. Edge and vertex points are completely covered by the sharp remainder.

## Verification and scope

The main proofs were checked independently within the research session. A symbolic expansion was used to audit one displayed polynomial identity in the auxiliary planar pair lemma; that identity and its proof are recorded explicitly. Numerical searches served only to find examples and reject false shortcuts.

This is an internally checked analytic draft, without external peer review or a Lean formalization. It is not a solution of the unrestricted closed-face problem.


# Part I — Weighted triangle lemma and the entire coplanar boundary

## 1. A weighted triangle lemma for actual closed segments

Let $0\in\operatorname{conv}\{A,B,C\}$, let $r_A=|A|$, and write $d_{AB}=d(0,[A,B])$, with analogous notation. For all nonnegative weights $x_A,x_B,x_C$,
\[
\boxed{\sum_i x_i^2r_i\ge2\sum_{i<j}x_ix_jd_{ij}.}
\tag{1}
\]

Here the distances are to the closed segments, including cases in which a perpendicular line foot lies outside its segment.

For completeness, first suppose the three radii are positive and zero is interior to a nondegenerate triangle. Put $A_i=r_i u_i$, with unit $u_i$, and $c_{ij}=\sqrt{(1+u_i\cdot u_j)/2}$. The point
\[
\frac{r_j A_i+r_i A_j}{r_i+r_j}\in[A_i,A_j]
\]
has norm $2r_ir_jc_{ij}/(r_i+r_j)\le\sqrt{r_ir_j}c_{ij}$. Consequently $d_{ij}\le\sqrt{r_ir_j}c_{ij}$.

The three consecutive angular gaps of the $u_i$ lie in $(0,\pi)$ and sum to $2\pi$. Their halves therefore form the angles of a triangle. The elementary identity
\[
c_{12}^2+c_{23}^2+c_{31}^2+2c_{12}c_{23}c_{31}=1
\]
shows that the symmetric matrix with diagonal 1 and off-diagonal entries $-c_{ij}$ has determinant zero. All its principal minors are nonnegative, so it is positive semidefinite. Apply its quadratic form to $(x_i\sqrt{r_i})_i$, and then use the segment bound to obtain (1). Boundary points and degenerate triangles follow by continuity. Explicitly, approximate the vertices by noncollinear vertices, keep a convex representation using the original coefficients, add a small positive amount to all three coefficients and renormalize, and translate the represented point to zero. These interior configurations converge to the original one.

In particular, taking weights $1,1,\sqrt2$ gives
\[
\boxed{|A|+|B|+2|C|\ge
2d_{AB}+2\sqrt2(d_{AC}+d_{BC}).}
\tag{2}
\]

## 2. Every coplanar four-point configuration has two zero facet distances

Let $V_1,\ldots,V_4$ lie in an affine plane of any Euclidean space and suppose $0\in\operatorname{conv}\{V_i\}$. Set
\[
F_i=\operatorname{conv}\{V_j:j\ne i\}.
\]
Then zero belongs to at least two of the $F_i$.

If zero is in the convex hull of at most two of the points, those two points belong to at least two different triples, proving the assertion. Otherwise Carathéodory gives a nondegenerate triangle, say $V_1V_2V_3$, with a strictly positive representation
\[
0=\sum_{i=1}^3\lambda_iV_i,\qquad \lambda_i>0,\qquad \sum_{i=1}^3\lambda_i=1.
\]
Because $V_4$ is in the affine span of this triangle, choose an affine dependence $\delta$ with $\delta_4>0$, $\sum_i\delta_i=0$, and $\sum_i\delta_iV_i=0$. Starting from $(\lambda_1,\lambda_2,\lambda_3,0)$, increase $t\ge0$ in $\lambda+t\delta$ until the first coefficient among indices $1,2,3$ reaches zero. The resulting coefficients are nonnegative, have sum 1, represent zero, and have positive fourth coefficient. This supplies a different triple containing zero.

After relabeling we may therefore assume
\[
0\in\operatorname{conv}\{A,B,C\}\cap\operatorname{conv}\{A,B,D\}.
\tag{3}
\]
Only the facets $BCD$ and $ACD$ can have positive distance.

## 3. Midpoint merging proves the sharp coplanar theorem

### Theorem

For any four coplanar points containing zero in their convex hull, including repeated points and all lower-dimensional degeneracies, let
\[
R=\sum_{i=1}^4|V_i|,
\qquad H=\sum_{i=1}^4 d(0,F_i).
\]
Then
\[
\boxed{R\ge2\sqrt2\,H.}
\tag{4}
\]

### Proof

Use (3) and put $E=(C+D)/2$. Then $0\in\operatorname{conv}\{A,B,E\}$. Indeed, if zero is on $[A,B]$, this is immediate. Otherwise, the set of all points $X$ for which $0\in\operatorname{conv}\{A,B,X\}$ is precisely the convex cone
\[
\{-sA-tB:s,t\ge0\}.
\]
Both $C$ and $D$ belong to that cone, so their midpoint does also.

The triangle inequality gives
\[
|A|+|B|+|C|+|D|\ge|A|+|B|+2|E|.
\tag{5}
\]
Also $[B,E]\subseteq\operatorname{conv}\{B,C,D\}$ and $[A,E]\subseteq\operatorname{conv}\{A,C,D\}$. Because the other two facet distances vanish,
\[
H\le d(0,[B,E])+d(0,[A,E]).
\tag{6}
\]
Apply (2) to the enclosing triangle $ABE$, and combine (5)–(6). This proves (4).

The proof gives the useful explicit nonnegative remainder
\[
\begin{aligned}
R-2\sqrt2 H\ge{}& |C|+|D|-2|E|+2d(0,[A,B])\\
&+2\sqrt2\bigl(d(0,[A,E])+d(0,[B,E])-H\bigr).
\end{aligned}
\tag{7}
\]

### Equality and sharpness

Apart from the zero configuration $V_1=\cdots=V_4=0$, equality holds precisely, up to relabeling, when
\[
\boxed{A=ru,\quad B=-ru,\quad C=D=rv,
\qquad r>0,\quad |u|=|v|=1,\quad u\cdot v=0.}
\tag{8}
\]

Here is the equality analysis. Equality in (7) forces $0\in[A,B]$. An endpoint case cannot give nonzero equality: if $A=0$, the relevant inequality is $|B|+2|E|\ge2\sqrt2d(0,[B,E])$, whereas its left side is at least three times the segment distance. If that distance vanishes, equality would force $R=0$. Thus write $A=au,B=-bu$, with $a,b>0$. If $E=0$, both segment distances in (6) vanish, also excluding nonzero equality. We may therefore write $E=rv$, with $r>0$ and $|v|=1$.

The already proved segment estimate gives
\[
d(0,[A,E])\le\sqrt{ar}\sqrt{\frac{1+u\cdot v}{2}},
\quad
d(0,[B,E])\le\sqrt{br}\sqrt{\frac{1-u\cdot v}{2}}.
\]
Applying Young's inequality in the normalization
\[
\sqrt{ar}\,c\le\frac{a}{2\sqrt2}+\frac{rc^2}{\sqrt2}
\]
to both terms proves $2\sqrt2(d_{AE}+d_{BE})\le a+b+2r$. If $u$ and $v$ are parallel, one segment distance is zero and equality is impossible: the nonzero half-angle factor would require both $a=r$ from the harmonic-to-geometric-mean segment bound and $a=2r$ from Young's inequality, or the analogous incompatible conditions for $b$. Otherwise both half-angle factors are positive. Equality in the two segment estimates gives $a=b=r$, while equality in Young's inequality gives the half-angle factors squared equal to $1/2$. Therefore
\[
a=b=r,\qquad u\cdot v=0.
\]

Equality in (5) makes $C,D$ nonnegative multiples of $v$, say $C=cv,D=dv$, with $(c+d)/2=r$. The distances to the triangles $BCD$ and $ACD$ are then $r\min(c,d)/\sqrt{r^2+\min(c,d)^2}$. Indeed, at a fixed coefficient of $B$ or $A$, the smallest admissible coordinate in the $v$ direction occurs on the segment joining that vertex to the smaller-radius point. Equality in (6), and strict monotonicity in $\min(c,d)$, force $\min(c,d)=r$, whence $c=d=r$. Conversely (8) gives $R=4r$ and $H=\sqrt2r$, so equality is attained.

Thus the entire degenerate tetrahedron boundary is settled, with a unique nonzero equality shape up to similarities and relabeling. The remaining compactness boundary with a nondegenerate tetrahedron and its distinguished point on a triangular facet is a separate case and is not settled by this theorem.


# Part II — Sharp edge remainder and two global shape theorems

Put $K=2\sqrt2$. For a tetrahedron $T=ABCD$ and a point $P\in T$, write

\[
R(P)=|P-A|+|P-B|+|P-C|+|P-D|,
\]

\[
H(P)=\sum_{F\text{ a face of }T}d(P,F),
\qquad \Phi(P)=R(P)-K H(P).
\]

We use the weighted closed-segment triangle inequality

\[
|Q-A|+|Q-B|+2|Q-X|
\ge K\bigl(d(Q,[A,X])+d(Q,[B,X])\bigr)
\tag{W}
\]

when $Q\in[A,B]$. This is the weights $1,1,\sqrt2$ case of the weighted triangle lemma proved in the companion coplanar note; the omitted additional term $2d(Q,[A,B])$ is zero.

We also use the coplanar equality theorem proved there: for every coplanar four-point configuration enclosing $P$, $\Phi(P)\ge0$. Apart from the zero configuration, equality holds only, up to relabeling and similarity, at

\[
A=P-ru,\quad B=P+ru,\quad C=D=P+rv,\qquad
r>0,\quad |u|=|v|=1,\quad u\cdot v=0.
\]

## 1. A sharp quantitative remainder on every edge

Let $Q\in[A,B]$, including endpoints, and put

\[
s=|Q-C|+|Q-D|,\qquad
d=\bigl||Q-C|-|Q-D|\bigr|,\qquad b=|CD|.
\]

For a nondegenerate tetrahedron, $s,b>0$. Then

\[
\boxed{\Phi(Q)\ge
\max\left\{d,\ s-\sqrt{s^2-b^2+d^2}\right\}
\ge\frac{b^2}{2s}>0.}
\tag{1}
\]

### Proof

The two faces containing $[A,B]$ have zero distance from $Q$. For $X=C$, each of the remaining two faces contains the corresponding segment $[A,C]$ or $[B,C]$. Thus (W) gives

\[
K H(Q)\le |Q-A|+|Q-B|+2|Q-C|.
\]

Subtracting from $R(Q)$ yields $\Phi(Q)\ge|Q-D|-|Q-C|$. Interchanging $C,D$ proves $\Phi(Q)\ge d$.

Now put $E=(C+D)/2$. The remaining two faces contain $[A,E]$ and $[B,E]$, so (W) also gives

\[
\Phi(Q)\ge |Q-C|+|Q-D|-2|Q-E|.
\]

The identity

\[
|C+D-2Q|^2=s^2-b^2+d^2
\]

gives the second expression in the maximum in (1).

For fixed $s,b$, the first expression $d$ increases with $d$, whereas the second decreases. They meet at

\[
d_0=\frac{b^2}{2s},
\qquad
s-\sqrt{s^2-b^2+d_0^2}=d_0.
\]

The triangle inequality gives $b\le s$, so the displayed square root is $s-d_0$. If $d\ge d_0$, the first expression is at least $d_0$; otherwise the second is at least $d_0$. This proves (1).

### Sharpness of the coefficient

Take

\[
A=(-1,0,0),\quad B=(1,0,0),\quad
C=(0,1,\varepsilon),\quad D=(0,1,-\varepsilon),\quad Q=0.
\]

The two positive-distance face projections lie inside their closed triangles, giving

\[
H(Q)=\sqrt2,\qquad
\Phi(Q)=2\sqrt{1+\varepsilon^2}-2.
\]

Here $b=2\varepsilon$ and $s=2\sqrt{1+\varepsilon^2}$, and

\[
\frac{\Phi(Q)s}{b^2}
=\frac{\sqrt{1+\varepsilon^2}}
{\sqrt{1+\varepsilon^2}+1}\longrightarrow\frac12.
\]

Therefore the coefficient $1/2$ in $\Phi(Q)\ge b^2/(2s)$ cannot be increased uniformly. The stronger maximum bound in (1) is attained exactly by this family.

## 2. An exact propagation estimate between opposite edges

Let $Q\in[A,B]$, $W\in[C,D]$, and

\[
P=(1-t)Q+tW,\qquad 0\le t\le1.
\]

Then

\[
\boxed{\Phi(P)\ge(1-t)\Phi(Q)
+t\bigl(|AB|-(K+1)|CD|\bigr).}
\tag{2}
\]

### The face-distance estimate

The faces $BCD$ and $ACD$ contain $W$. Convexity of distance to a convex set gives

\[
d(P,BCD)\le(1-t)d(Q,BCD),\qquad
d(P,ACD)\le(1-t)d(Q,ACD).
\]

The faces $ABD$ and $ABC$ contain $Q$, so

\[
d(P,ABD)\le t\,d(W,ABD)\le t|W-D|,
\]

\[
d(P,ABC)\le t\,d(W,ABC)\le t|W-C|.
\]

Since $W\in[C,D]$, $|W-C|+|W-D|=|CD|$. Hence

\[
\boxed{H(P)\le(1-t)H(Q)+t|CD|.}
\tag{3}
\]

### The vertex-distance estimate

The triangle inequality gives $|P-A|+|P-B|\ge|AB|$. For the other two vertices, reverse triangle inequalities give

\[
|P-C|\ge(1-t)|Q-C|-t|W-C|,
\]

\[
|P-D|\ge(1-t)|Q-D|-t|W-D|.
\]

Adding, and using $|Q-A|+|Q-B|=|AB|$, yields

\[
\boxed{R(P)\ge(1-t)R(Q)+t\bigl(|AB|-|CD|\bigr).}
\tag{4}
\]

Subtracting $K$ times (3) from (4) proves (2). No differentiability or interior-point hypothesis is used.

Combining (1) and (2) gives the explicit pointwise remainder

\[
\boxed{\Phi(P)\ge
(1-t)\frac{|CD|^2}{2(|QC|+|QD|)}
+t\bigl(|AB|-(K+1)|CD|\bigr).}
\tag{5}
\]

## 3. An explicit shape class valid for every point

### Theorem

If a nondegenerate tetrahedron has a pair of opposite edges satisfying

\[
\boxed{|AB|\ge(1+2\sqrt2)|CD|,}
\tag{6}
\]

then

\[
\boxed{R(P)>2\sqrt2\,H(P)\qquad\text{for every }P\in T.}
\tag{7}
\]

### Proof

Every point of $T$ has a representation $P=(1-t)Q+tW$ with $Q\in[A,B]$, $W\in[C,D]$, by grouping its barycentric coefficients into those two pairs.

If $t<1$, (2), (6), and (1) give $\Phi(P)\ge(1-t)\Phi(Q)>0$. If $t=1$, apply (1) to the opposite edge $[C,D]$.

The criterion controls the whole tetrahedron, including its interior and all boundary points. No optimality is asserted for the sufficient threshold $1+2\sqrt2$.

### A uniform explicit positive remainder

Let $D=\operatorname{diam}(T)$, $a=|AB|$, $b=|CD|$, and assume (6). Put

\[
u=\frac{b^2}{4D},\qquad
v=\frac{a^2}{4D},\qquad w=(K+1)a-b.
\]

Because $|QC|+|QD|\le2D$, (1) and (2) give $\Phi(P)\ge(1-t)u$. Reversing the roles of the two opposite edges gives $\Phi(P)\ge tv-(1-t)w$. The maximum of these two affine functions has minimum $uv/(u+v+w)$ on $[0,1]$. Thus

\[
\boxed{\Phi(P)\ge\frac{uv}{u+v+w}
=\frac{a^2b^2}
{4D\bigl(a^2+b^2+4D((K+1)a-b)\bigr)}>0.}
\tag{8}
\]

### Necessary restrictions on counterexamples

In any nondegenerate counterexample, each of the three opposite-edge length ratios must lie strictly between

\[
\frac1{1+2\sqrt2}
\quad\text{and}\quad
1+2\sqrt2.
\tag{9}
\]

## 4. An explicit neighborhood of the sharp collapsed shape

Suppose, after relabeling and a similarity, the vertices satisfy

\[
|A+e_1|\le\delta,\quad |B-e_1|\le\delta,\quad
|C-e_2|\le\delta,\quad |D-e_2|\le\delta,
\]

where $e_1,e_2$ are perpendicular unit vectors. Then

\[
|AB|\ge2-2\delta,\qquad |CD|\le2\delta.
\]

Therefore (6) holds whenever

\[
\boxed{\delta\le\frac1{2+2\sqrt2}
=\frac{\sqrt2-1}{2}.}
\tag{10}
\]

In particular, $\delta\le1/5$ proves the strict inequality for every point of every nondegenerate tetrahedron in this neighborhood. The distinguished point need not itself be close to the midpoint of $AB$.

## 5. An explicit theorem for flat tetrahedra

### Theorem

Every nondegenerate tetrahedron satisfying

\[
\boxed{\frac{\operatorname{Vol}(T)}
{\operatorname{diam}(T)^3}\le10^{-8}}
\tag{11}
\]

obeys

\[
\boxed{R(P)>2\sqrt2\,H(P)\qquad\text{for all }P\in T.}
\tag{12}
\]

Here volume is ordinary three-dimensional volume, and diameter is the longest edge length.

### 5.1 A stronger coplanar remainder

For a coplanar configuration containing zero, relabel the vertices so that

\[
0\in\operatorname{conv}\{A,B,C\}\cap
\operatorname{conv}\{A,B,D\}.
\]

Such a relabeling always exists by the two-zero-facet lemma in the coplanar note. Put

\[
p=|A|+|B|,\quad s=|C|+|D|,\quad
\rho=p+s,\quad q=d(0,[A,B]),\quad b=|CD|.
\]

The weighted triangle inequality, retaining its additional $2q$ term, gives

\[
\rho-KH\ge2q+\bigl||C|-|D|\bigr|.
\]

The same inequality using the midpoint of $CD$ gives

\[
\rho-KH\ge2q+s-|C+D|.
\]

The argument of Section 1 therefore proves, when $s>0$,

\[
\boxed{\rho-KH\ge2q+\frac{b^2}{2s}.}
\tag{13}
\]

The retained term $\rho-KH\ge2q$ is valid also when $s=0$; no division is needed in that case. Also the only potentially positive facet distances are at most $|A|$ and $|B|$, respectively, so

\[
\boxed{H\le p.}
\tag{14}
\]

### 5.2 Projection to a plane with controlled error

Normalize $\operatorname{diam}(T)=1$, fix any $P\in T$, and translate $P$ to zero. Choose a diameter edge, and among the two other vertices choose the one whose distance $w$ to that edge's line is larger. These three vertices determine a face plane. Let $d$ be the remaining vertex's distance to this plane.

Then $d\le w$ and

\[
\operatorname{Vol}(T)=\frac{wd}{6},
\qquad
d\le\sqrt{6\operatorname{Vol}(T)}.
\]

The plane parallel to this face and passing through zero lies between the face plane and the remaining vertex, since $P\in T$. Orthogonally project all four vertices onto it. Every vertex moves by at most

\[
\varepsilon:=d\le\sqrt6\,10^{-4}<\frac1{4000}.
\tag{15}
\]

Write primes for the projected quantities and put $\rho=R'$. The original diameter edge is parallel to the projection plane, so its projected length is still 1. Consequently $\rho\ge1$.

Projection decreases every vertex norm, so $R\ge R'$. Corresponding faces have Hausdorff distance at most $\varepsilon$, hence $H\le H'+4\varepsilon$. Thus

\[
\boxed{\Phi\ge\Phi'-4K\varepsilon.}
\tag{16}
\]

### 5.3 A positive coplanar gap when opposite edges are balanced

If the original tetrahedron satisfies the opposite-edge criterion (6), the result is already proved. Otherwise every opposite pair satisfies both length ratios strictly less than $K+1<4$.

Relabel the projected vertices using the two-zero-facet lemma, and use the notation $p,s,\rho,q$ of Section 5.1. Let $a'=|A'B'|$, $b'=|C'D'|$, and let $a,b$ be the corresponding original edge lengths. Since orthogonal projection contracts edges and each endpoint moves by at most $\varepsilon$,

\[
b'\ge b-2\varepsilon>\frac a4-2\varepsilon
\ge\frac{a'}4-2\varepsilon.
\tag{17}
\]

We claim

\[
\boxed{\Phi'\ge\frac{\rho}{256}.}
\tag{18}
\]

If $p\le\rho/3$, (14) gives

\[
\Phi'\ge\rho-Kp\ge(1-K/3)\rho>\rho/256.
\]

Suppose $p>\rho/3$. If $q\ge\rho/512$, the retained $2q$ term gives $\Phi'\ge2q\ge\rho/256$. If instead $q<\rho/512$, a nearest point on $[A',B']$ and the triangle inequality give

\[
a'\ge p-2q>\frac{253\rho}{768}.
\]

By (15), $\varepsilon<1/4000<\rho/512$. Combining with (17) yields

\[
b'>\frac{253\rho}{3072}-\frac{2\rho}{512}
=\frac{241\rho}{3072}>\frac{\rho}{13}.
\]

In particular $s>0$. Since $s=\rho-p<2\rho/3$, (13) implies

\[
\Phi'\ge\frac{b'^2}{2s}>
\frac{3\rho}{676}>\frac{\rho}{256}.
\]

This proves (18) in every case.

### 5.4 Completion and an explicit gap

Equations (15), (16), and (18), together with $\rho\ge1$, give

\[
\boxed{\Phi>
\frac1{256}-\frac K{1000}>0.}
\tag{19}
\]

This proves the theorem in the case where no opposite-edge criterion holds; the complementary case was proved in Section 3. The same argument works for every distinguished point $P$, with constants independent of $P$.

For general diameter $L$, the balanced-edge case has the quantitative bound

\[
\Phi(P)>L\left(\frac1{256}-\frac{2\sqrt2}{1000}\right).
\]

No uniform positive gap over all flat shapes is asserted: the unbalanced-edge class contains the sharp degenerating family.

### 5.5 A qualitative compactness consequence

The same qualitative flatness conclusion also follows from the coplanar equality classification and the opposite-edge theorem alone. Indeed, any sequence of counterexamples with normalized volumes tending to zero can be translated to $P=0$ and normalized to diameter 1.

Every vertex then lies in the closed unit ball: for a convex representation $0=\sum_j\lambda_jV_j$,

\[
|V_i|=\left|\sum_j\lambda_j(V_i-V_j)\right|
\le\sum_j\lambda_j|V_i-V_j|\le1.
\]

After a subsequence the four vertices converge to a coplanar configuration of diameter 1 containing zero.

Both $R$ and $H$ are continuous in the vertices. For $H$, corresponding convex combinations show that the Hausdorff distance between corresponding faces is at most the maximum displacement of their vertices. Hence the limiting configuration has $\Phi\le0$. The coplanar theorem gives $\Phi\ge0$, so equality holds.

The equality classification, together with diameter 1, forces the limit, after relabeling, to have

\[
A=-\frac12u,\quad B=\frac12u,\quad
C=D=\frac12v,\qquad u\perp v.
\]

Thus $|AB|\to1$ and $|CD|\to0$, and eventually the opposite-edge theorem contradicts the supposed counterexamples. The effective argument above supplies the explicit threshold $10^{-8}$ in place of this qualitative conclusion.

## 6. Consequences and limits

The degeneration approaching the sharp constant is no longer an unresolved local obstruction: an explicit neighborhood of its tetrahedron shapes is settled for every point. Every hypothetical counterexample must have normalized volume greater than $10^{-8}$, as well as the opposite-edge restrictions (9).

After diameter normalization, any remaining counterexample lies in a compact set with volume at least $10^{-8}$, separated explicitly from all degenerate tetrahedra. These results do not settle the remaining nondegenerate configurations.

# Part III — The remaining interior stationary patterns

## 6. Three support types at a full interior stationary point

Let a nondegenerate tetrahedron strictly enclose zero, and suppose $H/R$ is stationary under arbitrary changes of its four vertices. Write $r_i=|V_i|$, let $X_i$ be the nearest point to zero on the opposite closed facet, and put

\[
X_i=h_i u_i=\sum_j Q_{ij}V_j.
\]

Here $h_i>0$, $|u_i|=1$, $Q\ge0$, every row of $Q$ sums to 1, and $Q_{ii}=0$. The nearest point and its barycentric coefficients are unique. The distance is therefore differentiable in the vertices, including when the nearest point lies on an edge or vertex: the envelope theorem applies to the unique minimizer of a smooth squared-norm function on a fixed coefficient simplex.

Let $c=H/R$. Then $0<c<1$: each facet distance is less than the average of the norms of its three vertices. For strictness, take the norm of the facet centroid and use strict convexity of the norm unless all three vertices are on the same ray; the latter is excluded by nondegeneracy.

Stationarity and the nearest-point inequality give

\[
c\frac{V_j}{r_j}=\sum_i Q_{ij}u_i,
\tag{9}
\]

\[
u_i\cdot V_j\ge h_i\quad(i\ne j),\qquad
Q_{ij}>0\Longrightarrow u_i\cdot V_j=h_i.
\tag{10}
\]

Taking the inner product of (9) with $V_j$ gives the radial equation

\[
cr_j=\sum_i Q_{ij}h_i.
\tag{11}
\]

### Every row and column has at least two positive entries

If row $i$ had a single positive entry $Q_{ij}=1$, then $X_i=V_j$ and $h_i=r_j$. Equation (11) would imply $cr_j\ge r_j$, contrary to $c<1$.

No column can vanish by (9). If column $j$ had a single positive entry, (9) would make its corresponding normal $u_i$ parallel to $V_j$, with the same direction. Equation (10) would give $h_i=r_j$, so $X_i=V_j$, reducing to the impossible single-entry row case.

Thus each row and column contains at most one off-diagonal zero.

### A zero incidence strictly decreases the vertex radius

If $Q_{ij}=0$, only normals $u_k$ with $k\ne i,j$ occur in (9) for vertex $j$. For each positive coefficient, (10) gives

\[
u_k\cdot V_i\ge h_k=u_k\cdot V_j.
\]

Hence

\[
V_j\cdot(V_i-V_j)\ge0,\qquad
r_i^2\ge r_j^2+|V_i-V_j|^2>r_j^2.
\tag{12}
\]

The directed graph of missing incidences $i\to j$ therefore has indegree and outdegree at most one and has no directed cycle. It is a union of directed paths.

### Two disjoint zero incidences are impossible

Let $V$ and $U$ be the matrices whose rows are the vertex vectors and normals, and let $D_h,D_r$ be the diagonal matrices of the $h_i,r_i$. Combining (9) with $QV=D_hU$ gives

\[
\left(Q^TD_h^{-1}Q-cD_r^{-1}\right)V=0.
\]

The matrix in parentheses is symmetric. The nullspace of $V^T$ is spanned by the strictly positive barycentric vector $\lambda$ of zero. Therefore

\[
Q^TD_h^{-1}Q-cD_r^{-1}=t\lambda\lambda^T.
\tag{13}
\]

All off-diagonal entries on the left are nonnegative. At least one is positive, since every row of $Q$ has at least two positive entries. Since $\lambda>0$, this proves $t>0$.

Suppose $Q_{ij}=Q_{k\ell}=0$, with $i,j,k,\ell$ all distinct. The $(j,\ell)$ entry of $Q^TD_h^{-1}Q$ vanishes: rows $j,\ell$ contribute zero by the diagonal zeros, and rows $i,k$ contribute zero by the two stipulated zeros. This contradicts $t\lambda_j\lambda_\ell>0$ in (13).

A path of length three contains two disjoint edges, so it too is excluded. Up to relabeling, the only possible zero patterns are consequently:

1. No off-diagonal zeros.
2. Exactly one off-diagonal zero.
3. Exactly two off-diagonal zeros, forming a directed path.

In the one-zero case $Q_{ij}=0$, every row contributing to (9) is also active at $V_i$, so (12) sharpens to

\[
V_j\cdot(V_i-V_j)=0.
\tag{14}
\]

This theorem is a necessary-condition reduction, not a proof of the desired constant. It applies to every full stationary point, not only local or global extrema.


# Part IV — Additional results for points in a facet interior

Put the containing facet in the horizontal plane and place \(P=0\). For the three other facets, write their actual projection directions as
\[
u_i=(s_i v_i,\sqrt{1-s_i^2}),\qquad 0<s_i\le1,\qquad
\sum_{i=1}^3\beta_i v_i=0,\quad\beta_i>0,
\]
where the \(v_i\) are planar unit vectors. Set
\[
T_i=\frac{\beta_j}{\beta_k}+\frac{\beta_k}{\beta_j},\quad
\delta_i=(K-T_i/s_i)_+,\quad a_i=(K-T_i)_+.
\]
The strict target inequality is proved in either of these regions:

1. At least one \(\delta_i\) vanishes, equivalently \(\max_i T_i/s_i\ge K\). In particular this includes any side-facet projection vector inclined at least \(45^\circ\) to the containing facet plane.
2. \(\sum_i a_i\le\sqrt2\), even if all three deficits are positive.

The still-unproved universal certificate is
\[
\left|\sum_i\delta_i u_i\right|\le1.
\]
The first region follows from a sharp planar pair inequality and a two-vector lifting lemma. The second follows from an exact ellipse bound and a quadratic function that is convex in each coordinate. The complete arguments follow in Appendices A and B.

The remaining facet-point region in this approach therefore has
\[
\delta_1,\delta_2,\delta_3>0,\qquad
\sum_i(K-T_i)_+>\sqrt2.
\]
In particular \(s_i>1/\sqrt2\) for every side-facet projection direction, and every ratio \(\beta_i/\beta_j\) lies strictly between \(\sqrt2-1\) and \(\sqrt2+1\). These conditions are necessary for the cases not covered by our certificate; they do not imply a counterexample.

# Part V — What is and is not resolved

The new global shape theorems apply to every point of each qualifying tetrahedron. They cover the sharp degenerating family and an explicit neighborhood around it, and the explicit volume theorem eliminates all sufficiently small normalized volumes.

A complete proof still needs a bound in the remaining compact set of nondegenerate shapes. An extremal interior point has one of the three support patterns proved in Part III. A facet-interior extremum must also evade the two certificates of Part IV. The number of patterns is finite, but each pattern contains a continuous family, and no exhaustive finite certificate for those families has been completed.

The supporting notes record further stationary identities and exact failures of tempting shortcuts. In particular, a nonregular tetrahedron with all four projection feet inside their facets is a full stationary point, so stationary configurations cannot simply be assumed regular. A symmetric facet-point stationary configuration has value \(R/H=2.9742216987\ldots<3\), so a lower bound of \(3\) cannot be used for the whole facet-boundary analysis.

Exploratory searches found no counterexample. Their lowest observed values approached \(2\sqrt2\) and the coplanar equality configuration. Those observations are not used in any proof above.

The remaining problem is still the original unrestricted closed-facet inequality. No global resolution is claimed.


# Appendix A — Complete proof of the two-deficit face certificate

## 1. Statement

Put $K=2\sqrt2$. Let $v_1,v_2,v_3$ be planar unit vectors and let $\beta_i>0$ satisfy

\[
\beta_1v_1+\beta_2v_2+\beta_3v_3=0.
\]

The noncollinear case is the main one; collinear limits follow by continuity. For $0<s_i\le1$, put

\[
u_i=(s_i v_i,\sqrt{1-s_i^2}),\qquad
T_i=\frac{\beta_j}{\beta_k}+\frac{\beta_k}{\beta_j},
\qquad
\delta_i=\left(K-\frac{T_i}{s_i}\right)_+.
\]

If at most two of the $\delta_i$ are positive, then

\[
\boxed{\left|\sum_i\delta_i u_i\right|\le1.}
\tag{1}
\]

For two positive deficits, equality is possible precisely, up to exchanging the two active indices and scaling the $\beta_i$, at

\[
\beta_1=\beta_2=1,\qquad \beta_3=\sqrt2,\qquad
v_1\cdot v_2=0,\qquad s_1=s_2=1.
\tag{2}
\]

The third deficit must vanish; its inclination is otherwise irrelevant to this branch.

## 2. A planar pair inequality

Set $a_i=(K-T_i)_+$. For every pair of indices,

\[
\boxed{|a_i v_i+a_jv_j|\le1.}
\tag{3}
\]

If either coefficient is zero, this follows from $0\le a_i\le K-2<1$. Thus suppose $a_1,a_2>0$ and normalize $\beta_3=1$, writing $\beta_1=a,\beta_2=b$. Then

\[
r<a,b<R,\qquad r=\sqrt2-1,\quad R=\sqrt2+1,
\]

\[
|a-b|<1<a+b,\qquad
v_1\cdot v_2=\frac{1-a^2-b^2}{2ab},
\]

and

\[
a_1=K-b-b^{-1},\qquad a_2=K-a-a^{-1}.
\]

Write $p=a+b$, $q=a-b$, and

\[
N=a^2b^2\left(1-|a_1v_1+a_2v_2|^2\right).
\]

Direct expansion gives

\[
N=A(p)+B(p)q^2+C(p)q^4,
\tag{4}
\]

where

\[
A(p)=\frac1{\sqrt2}(p-\sqrt2)^2
\left(p-\frac1{\sqrt2}\right),
\]

\[
B(p)=-\frac{p^3}{\sqrt2}+3p^2
-\frac{5p}{\sqrt2}+\frac32,
\qquad
C(p)=\frac p{\sqrt2}-2.
\]

For fixed $p$, the allowed values satisfy

\[
0\le q^2\le Q(p)^2,\qquad
Q(p)=\min\{1,p-2r,2R-p\}.
\]

If $p\le2\sqrt2$, (4) is concave as a polynomial in $q^2$, so its minimum is at an endpoint. If $p\ge2\sqrt2$, it is decreasing on $0\le q^2\le1$. Indeed, putting $p=2\sqrt2+z$, $z\ge0$, gives

\[
B(p)+2C(p)
=-\frac12-\frac{3z}{\sqrt2}-3z^2-\frac{z^3}{\sqrt2}<0.
\]

Since $C(p)\ge0$, the derivative $B(p)+2C(p)q^2$ is no larger than this expression.

It remains to check the endpoints. At $q=0$, $N=A(p)\ge0$ because $p\ge1$. At $|q|=Q(p)$, either $|a-b|=1$ or one of $a,b$ equals $r$ or $R$. In the first case the unit vectors $v_1,v_2$ are antiparallel, so the pair norm is $|a_1-a_2|<1$. In the latter cases one coefficient vanishes and the other is at most $K-2<1$. Thus all endpoints give $N\ge0$.

Equality requires $q=0$ and $p=\sqrt2$, yielding $a=b=1/\sqrt2$ and $v_1\cdot v_2=0$. This is equivalent to (2)'s ratio of $\beta_i$.

## 3. A two-vector lifting lemma

Let $v_1,v_2$ be any unit vectors in a Euclidean plane, and let $0\le d_i\le\sqrt3/2$ satisfy

\[
|d_1v_1+d_2v_2|\le1.
\]

For arbitrary $0\le s_1,s_2\le1$, define

\[
Y_i=d_i s_i^2(s_i v_i,\sqrt{1-s_i^2}).
\]

Then

\[
\boxed{|Y_1+Y_2|\le1.}
\tag{5}
\]

If $d_1+d_2\le1$, this is immediate from $|Y_i|\le d_i$. Otherwise the inner product $v_1\cdot v_2$ is at most $(1-d_1^2-d_2^2)/(2d_1d_2)$. Increasing that inner product can only increase the lifted sum's squared norm, so it suffices to use this upper bound.

Write $x=s_1$, $y=s_2$ and define

\[
p=x^3y^3,\quad
A=x^4-p,\quad C=y^4-p,\quad
B=x^2y^2\sqrt{(1-x^2)(1-y^2)}.
\]

The squared norm is bounded by

\[
F=p+A d_1^2+C d_2^2+2B d_1d_2.
\tag{6}
\]

At most one of $A,C$ is negative.

### Case 1: the maximum on the coefficient square occurs at its upper corner

If $A,C\ge0$, (6) increases in both coefficients and its maximum is at $d_1=d_2=\sqrt3/2$. The same corner also covers part of the remaining case below.

At that corner, writing $u=x^2,v=y^2$ gives

\[
F=\frac34(u^2+v^2)-\frac12(uv)^{3/2}
+\frac32uv\sqrt{(1-u)(1-v)}.
\]

Since $\sqrt{(1-u)(1-v)}\le1-\sqrt{uv}$,

\[
F\le\frac34(u+v)^2-2(uv)^{3/2}.
\]

If $u+v\le1$, this is at most $3/4$. Otherwise put $w=u+v\in[1,2]$. Since $uv\ge w-1$,

\[
F\le\frac34w^2-2(w-1)^{3/2}\le1.
\]

The last function is increasing on $[1,2]$, because its derivative is $\frac32(w-2\sqrt{w-1})\ge0$, and it equals 1 at $w=2$.

### Case 2: one diagonal coefficient is negative

By symmetry suppose $A<0$, hence $x<y^3$ and $C>0$. The expression increases in $d_2$, so take $d_2=\sqrt3/2$. If $B\ge-A$, the maximum over $d_1$ is again the upper corner. If $B<-A$, its maximum is the interior quadratic maximum

\[
F\le p+\frac34\left(C+\frac{B^2}{-A}\right)
\le p+\frac34(C+B).
\]

Using $p\le(x^6+y^6)/2$ and

\[
B\le\frac12\bigl(x^4-x^6+y^4-y^6\bigr)
\]

gives

\[
F\le\frac38x^4-\frac14x^6
+\frac98y^4-\frac14y^6.
\]

The function $\frac38x^4-\frac14x^6$ increases on $[0,1]$. Since $x<y^3$,

\[
F\le f(y):=\frac98y^4-\frac14y^6
+\frac38y^{12}-\frac14y^{18}\le1.
\]

Indeed,

\[
f'(y)=\frac32y^3\bigl(3-y^2+3y^8-3y^{14}\bigr)\ge0,
\qquad f(1)=1.
\]

This proves the lifting lemma.

## 4. Applying the lifting lemma to the deficits

For an active deficit put $a_i=K-T_i>0$. Since $T_i\ge2$,

\[
0<a_i\le K-2<\frac{\sqrt3}{2}.
\]

Moreover,

\[
\delta_i\le a_i s_i^2.
\tag{7}
\]

To check this, multiply the difference by $s_i$ and factor:

\[
s_i(a_i s_i^2-\delta_i)
=(1-s_i)\left[T_i(1+s_i+s_i^2)
-Ks_i(1+s_i)\right].
\]

The bracket equals $T_i-(K-T_i)s_i(1+s_i)$ and is at least

\[
3T_i-2K\ge6-4\sqrt2>0.
\]

Thus equality in (7), for an active deficit, requires $s_i=1$.

With two active deficits define $d_i=\delta_i/s_i^2$. Then $0<d_i\le a_i<\sqrt3/2$. Section 2 gives $|a_1v_1+a_2v_2|\le1$. Each of the four vertices

\[
0,\quad a_1v_1,\quad a_2v_2,\quad a_1v_1+a_2v_2
\]

lies in the unit disk. Its convexity implies $|d_1v_1+d_2v_2|\le1$. Applying (5) gives

\[
\left|\delta_1u_1+\delta_2u_2\right|
=\left|\sum_{i=1}^2d_i s_i^2u_i\right|\le1,
\]

as required. With one active deficit the stronger bound $|\delta_i u_i|\le K-2<1$ is immediate.

For equality with two active deficits, the strict cap $d_i<\sqrt3/2$ and the lifting proof force $s_1=s_2=1$; alternatively all nontrivial lifted cases retain strictness in the proof above. The planar equality classification then gives (2).

## 5. Remaining branch

The argument settles every proposed face certificate for which at least one deficit vanishes. It does not settle configurations with three positive deficits. In particular, the lifting lemma in Section 3 cannot simply be extended to three arbitrary vectors with the same cap $\sqrt3/2$ and all planar subset sums bounded by 1; exploratory calculations produce counterexamples to that stronger auxiliary statement.

## 6. A strict closed-face theorem for actual tetrahedra

Let $P$ lie in the relative interior of a triangular facet of a nondegenerate tetrahedron. Translate $P$ to zero, put that facet in the horizontal plane, and label its vertices $V_1,V_2,V_3$ and the remaining vertex $V_4$, with $V_4$ strictly above the plane. Let

\[
R=\sum_{j=1}^4|V_j|,\qquad
h_i=d\bigl(0,\operatorname{conv}\{V_j:j\ne i\}\bigr),
\qquad H=h_1+h_2+h_3.
\]

Here $h_1,h_2,h_3>0$ and $h_4=0$. For $i=1,2,3$, let $X_i$ be the nearest point on the corresponding closed triangular face, and write

\[
u_i=X_i/h_i=(s_i v_i,\sqrt{1-s_i^2}).
\]

Then $s_i>0$, and the planar unit vectors $v_i$ admit a positive relation $\sum_i\beta_i v_i=0$. Define $T_i$ as in Section 1.

### Theorem

If

\[
\boxed{\max_{i=1,2,3}\frac{T_i}{s_i}\ge2\sqrt2,}
\tag{8}
\]

then

\[
\boxed{R>2\sqrt2\,H.}
\tag{9}
\]

Condition (8) says exactly that at most two of the deficits in Section 1 are positive. In particular, it holds whenever at least one $s_i\le1/\sqrt2$: a side-face projection vector inclined by at least $45^\circ$ to the base plane is sufficient.

### Why the planar positive relation exists

Every $X_i$ lies in the tetrahedron, so its vertical coordinate is nonnegative. The nearest-point inequality says

\[
u_i\cdot V_j\ge h_i>0\qquad(j\ne i).
\tag{10}
\]

Taking $j\in\{1,2,3\}\setminus\{i\}$ shows $s_i>0$ and $v_i\cdot V_j>0$.

The three base vertices strictly enclose zero. Consequently every nonzero planar vector $-w$ is a nonnegative combination of two of those vertices, say $V_j,V_k$. For the remaining index $i$, (10) gives $v_i\cdot(-w)>0$. Thus for every nonzero $w$ some $v_i$ has negative scalar product with $w$. The $v_i$ are therefore not contained in any closed half-plane through zero, and zero lies strictly inside their convex hull. This supplies the positive coefficients $\beta_i$.

### Direct dual proof

For each base index $j$, let $\{i,k\}=\{1,2,3\}\setminus\{j\}$. The swapped-coefficient vector

\[
z_j=\frac{\beta_k v_i+\beta_i v_k}{\beta_j}
\]

is a unit vector. Indeed, swapping the two coefficients does not change the squared norm, and

\[
|\beta_i v_i+\beta_k v_k|=\beta_j.
\]

Since $V_j$ is horizontal, (10) gives $v_i\cdot V_j\ge h_i/s_i$ and $v_k\cdot V_j\ge h_k/s_k$. Therefore

\[
|V_j|\ge z_j\cdot V_j
\ge\frac{\beta_k}{\beta_j}\frac{h_i}{s_i}
+\frac{\beta_i}{\beta_j}\frac{h_k}{s_k}.
\]

Adding over the three base vertices yields

\[
\sum_{j=1}^3|V_j|\ge\sum_{i=1}^3\frac{T_i}{s_i}h_i.
\tag{11}
\]

Put $w=\sum_i\delta_i u_i$. Condition (8) and Section 1 give $|w|\le1$. Since $V_4$ lies on each of the other three faces, (10) gives

\[
|V_4|\ge w\cdot V_4\ge\sum_i\delta_i h_i.
\tag{12}
\]

Combining (11)–(12) proves

\[
R\ge\sum_i\left(\frac{T_i}{s_i}+\delta_i\right)h_i
\ge K H.
\]

The first inequality in (12) is always strict in this physical setting. If $|w|<1$, this follows from $V_4\ne0$. If $|w|=1$, Section 1's equality classification makes both active $u_i$ horizontal, hence $w$ horizontal; the apex $V_4$ has a nonzero vertical coordinate and cannot be parallel to $w$. Cauchy's inequality is again strict. This proves (9).

### What remains on the nondegenerate face boundary

The unresolved part of the physical face-point case is now restricted to

\[
\frac{T_i}{s_i}<2\sqrt2\qquad(i=1,2,3).
\]

In particular, every $s_i>1/\sqrt2$, and every ratio between two of the positive relation coefficients lies strictly between $\sqrt2-1$ and $\sqrt2+1$. These necessary restrictions do not by themselves prove the remaining three-positive-deficit inequality.

# Appendix B — A certificate covering an additional three-deficit region

## 1. The proposed certificate

Put \(K=2\sqrt2\). Let \(v_1,v_2,v_3\) be noncollinear planar unit vectors with a positive relation
\[
\beta_1v_1+\beta_2v_2+\beta_3v_3=0,
\qquad \beta_i>0.
\]
For \(0<s_i\le1\), define
\[
u_i=(s_i v_i,z_i),\quad z_i=\sqrt{1-s_i^2},\qquad
T_i=\frac{\beta_j}{\beta_k}+\frac{\beta_k}{\beta_j},
\]
\[
L_i=T_i/s_i,
\qquad \delta_i=(K-L_i)_+.
\tag{1}
\]
The proposed universal lemma is
\[
\left|\sum_{i=1}^3\delta_i u_i\right|\le1.
\tag{2}
\]

Here is why (2) would settle the physical three-positive-height face boundary. Put the zero-height normal at \(u_4=-e_3\). The three base cone projections are planar. In the cone omitting index \(j\), the vector
\[
w_j=\frac{\beta_k}{\beta_j}v_i+
\frac{\beta_i}{\beta_j}v_k
\]
is a unit vector: its norm equals that of
\((\beta_i v_i+\beta_k v_k)/\beta_j=-v_j\), because swapping the two coefficients leaves the norm squared unchanged. Thus
\[
g_1+g_2+g_3\ge\sum_i L_i h_i.
\tag{3}
\]
If (2) holds, its vector is feasible for the dual of the remaining cone, giving
\(g_4\ge\sum_i\delta_i h_i\). Since \(L_i+\delta_i\ge K\), the desired coefficient follows.

The companion note `face_two_active_certificate.md` proves (2) whenever at most two deficits are positive. Its planar pair theorem also gives, for
\[
a_i=(K-T_i)_+,
\tag{4}
\]
the inequalities
\[
|a_i v_i+a_jv_j|\le1.
\tag{5}
\]
Equality in (5) occurs only when, after scaling and relabeling,
\(\beta_i=\beta_j=1\), \(\beta_k=\sqrt2\). Then
\(a_i=a_j=1/\sqrt2\), \(a_k=K-2\).

## 2. A valid ellipse bound

Set
\[
x_i=\delta_i s_i=(Ks_i-T_i)_+,
\qquad y_i=\delta_i z_i.
\]
Then \(0\le x_i\le a_i\). When \(a_i>0\), direct substitution gives
\[
y_i^2=
\frac{x_i^2(a_i-x_i)(K+T_i+x_i)}{(x_i+T_i)^2}.
\tag{6}
\]
The function
\[
f(x)=\frac{x(K+T+x)}{(x+T)^2}
\]
has derivative of the sign of
\(T(K+T)-(K-T)x\), which is positive on \(0\le x\le K-T\), since its endpoint lower bound is \(K(3T-K)>0\). Consequently
\[
\boxed{y_i^2\le\frac{2a_i}{K}x_i(a_i-x_i).}
\tag{7}
\]
The assertion is also valid when \(a_i=0\), because then \(x_i=y_i=0\).

An earlier exploratory expression with coefficient \(1-T_i^2/8\) was incorrect and is not used. The valid endpoint coefficient is exactly \(2a_i/K\).

Write
\[
A=\sum_i a_i,\qquad d=2A/K=A/\sqrt2.
\]
Cauchy's inequality and (7) imply
\[
\left(\sum_i y_i\right)^2
\le d\sum_i x_i(a_i-x_i).
\]
Therefore the following quadratic box inequality is sufficient for (2):
\[
\boxed{
F(x):=\left|\sum_i x_i v_i\right|^2
+d\sum_i x_i(a_i-x_i)\le1
\quad(0\le x_i\le a_i).
}
\tag{8}
\]
The coefficients \(a_i\) in (8) must retain their relation (4) to the enclosing triangle. No general box theorem with only upper bounds on the \(a_i\) has been proved.

## 3. A proved branch allowing all three deficits to be positive

### Theorem

If
\[
\boxed{\sum_{i=1}^3(K-T_i)_+\le\sqrt2,}
\tag{9}
\]
then (2) holds, in fact strictly. This condition permits all three deficits to be positive.

### Proof

First every subset sum of the vectors \(a_i v_i\) lies in the unit disk. The empty sum and the singleton sums do, since \(a_i\le K-2<1\). Pair sums do by (5). For the full sum \(W=\sum_i a_i v_i\), suppose its norm exceeded all three pair norms. Then
\[
|W|^2>|W-a_i v_i|^2
\quad\Longrightarrow\quad
W\cdot v_i>a_i/2\ge0
\]
for every \(i\) with \(a_i>0\). If any coefficient is zero the full sum is already a pair sum; otherwise the strict positivity for all three indices contradicts \(\sum_i\beta_i v_i=0\). Hence the full sum is no larger than the largest pair sum.

Under (9), \(d\le1\). With the other coordinates fixed, the coefficient of \(x_i^2\) in \(F\) is \(1-d\ge0\). Thus \(F\) is convex in each coordinate separately, and its maximum on the box is attained at a vertex. At such a vertex, every term \(x_i(a_i-x_i)\) vanishes, and \(F\) is the squared norm of a subset sum. This proves (8).

For strictness, equality in a planar pair sum would force
\[
A=\sqrt2+(K-2)=3\sqrt2-2>\sqrt2,
\]
contradicting (9). Hence every box vertex has \(F<1\), and the same is true throughout the box. Therefore \(|\sum_i\delta_i u_i|<1\). This completes the proof.

In the physical tetrahedron setting of Section 1, the apex cone distance is positive. The strict norm bound yields a strict improvement over its proposed dual value, so (9) gives the strict closed-face inequality \(R>K H\).

For a concrete nonempty all-positive-deficit instance of (9), take \(\beta=(12/25,1,1)\). Then
\[
T_1=2,\qquad T_2=T_3=\frac{769}{300},
\qquad A=6\sqrt2-\frac{1069}{150}<\sqrt2.
\]
Choosing all three \(s_i\) sufficiently close to 1 makes all three deficits positive while preserving (9).
