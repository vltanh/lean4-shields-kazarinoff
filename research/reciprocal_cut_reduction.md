# A sharp five-halves region from reciprocal pair norms

Research proof draft, 2026-12-13. Sections 1–7 prove the all-height `5/2`
inequality whenever the reciprocal opposite-pair norms sum to at least
ten. The proof works in a scalar domain larger than the realizable
Euclidean domain. Sections 8–9 prove two additional all-height regions
by explicit pair certificates. The unrestricted `5/2` coefficient
remains open; after the first theorem its remaining full-rank normal
regime has reciprocal sum strictly below ten.

All arguments below are analytic. No search output, numerical optimizer,
Lean build, or computer-checked assertion is a premise.

## 1. The scalar domain and the theorem

For four unit vectors with a positive balance

\[
\sum_{i=1}^4\alpha_i u_i=0,\qquad
\alpha_i>0,\qquad\sum_i\alpha_i=1,
\]

write `d_ij=norm(alpha_i u_i+alpha_j u_j)`. Opposite pairs have the same
norm. More generally, the scalar results below use only the following
data, without assuming that a Gram matrix realizing them exists:

\[
\begin{gathered}
0\le\alpha_i\le\tfrac12,\qquad \sum_i\alpha_i=1,\\
d_{ij}=d_{kl}>0\quad\text{when }\{i,j,k,l\}=\{1,2,3,4\},\\
|\alpha_i-\alpha_j|\le d_{ij}\le\alpha_i+\alpha_j,\\
d_{12}^2+d_{13}^2+d_{14}^2=\sum_i\alpha_i^2.
\end{gathered}
\tag{1}
\]

The pair inequalities apply also to the complementary pair. Expansion
gives the identity

\[
1-(d_{12}+d_{13}+d_{14})
=\sum_{ij\mid kl}
 (\alpha_i+\alpha_j-d_{ij})
 (\alpha_k+\alpha_l-d_{ij})\ge0.
\tag{2}
\]

Put `R=1/d_12+1/d_13+1/d_14`. For a nonempty index set `S`, the cut
associated with the original and swapped balancing-vector certificates
is

\[
F(S)=\sum_{\{i,j\}\subset S}
 \frac{\alpha_i+\alpha_j}{d_{ij}}
 +\sum_{i\in S,\ j\notin S}
 \frac{\max(\alpha_i,\alpha_j)}{d_{ij}}.
\tag{3}
\]

The finite height decomposition in
[`edge_face_nine_quarters.md`](edge_face_nine_quarters.md), Section 8,
shows that the fifteen inequalities `F(S)>=(5/2)|S|` imply the all-height
halfspace inequality for any actual normal configuration realizing the
scalar data. Unlike the unrestricted cut proposal, the conditional
statement considered here assumes

\[
R\ge10. \tag{4}
\]

**Theorem.** Under (1) and (4), every nonempty cut satisfies

\[
\boxed{F(S)\ge\tfrac52|S|.}
\]

Consequently every actual enclosing normal configuration satisfying
(4) has `Q>=(5/2)H` for every nonnegative height vector. Sections 2–7
prove the theorem. An unconditional singleton bound is false, so (4)
cannot simply be omitted from this restricted-certificate argument.

## 2. Full and double cuts are already settled

The full cut is exactly `R`, so (4) settles it.

For a double cut, let `A` be the sum of the two weights inside the cut,
let `x` be their common pair denominator, and let `y,z` be the other
denominators. Put `V=1/y+1/z`. Each crossing denominator has numerator at
least `max(A,1-A)`, and hence

\[
F(S)\ge A/x+\max(A,1-A)V. \tag{5}
\]

If `A>=1/2`, this is at least `R/2>=5`. If `A<=1/2` and `1/x<=V`, then

\[
A/x+(1-A)V-R/2=(1/2-A)(V-1/x)\ge0.
\]

In the remaining case, `A<=1/2`, `1/x>V`, and `A>=x` by the pair cap.
Therefore

\[
A/x+(1-A)V\ge1+(1-x)V\ge5, \tag{6}
\]

because (2) gives `y+z<=1-x`, and Cauchy gives
`V>=4/(y+z)>=4/(1-x)`. Thus all six double cuts are proved. This argument
needs (2) and the upper pair caps, but not the squared identity separately.

## 3. Complementation turns triples into singletons

Define `alpha'_i=1/2-alpha_i`. The primed weights are nonnegative and sum
to one. Moreover,

\[
\sum_i(\alpha'_i)^2=\sum_i\alpha_i^2,
\quad |\alpha'_i-\alpha'_j|=|\alpha_i-\alpha_j|,
\quad \alpha'_i+\alpha'_j=\alpha_k+\alpha_l.
\tag{7}
\]

Thus the same three denominators satisfy precisely the same upper and
lower pair bounds for the primed weights, and (1), (2), and (4) are
preserved. For the triple omitting `p`, each opposite-pair denominator
has coefficient `1-min(alpha_p,alpha_j)`. Since

\[
1-\min(\alpha_p,\alpha_j)
=\tfrac12+\max(\alpha'_p,\alpha'_j),
\]

one gets the exact identity

\[
F_{\alpha}(\{1,2,3,4\}\setminus\{p\})
=\tfrac12R+F_{\alpha'}(\{p\}). \tag{8}
\]

Consequently the conditional fifteen-cut statement is equivalent to its
four singleton inequalities. In one direction this is immediate; in the
other, (8) supplies the triples, while Section 2 supplies doubles and
the full cut.

## 4. Only one ordered singleton remains

Sort the weights as `a<=b<=c<=d`, and label the three pair denominators

\[
x=d_{ab}=d_{cd},\quad
y=d_{ac}=d_{bd},\quad
z=d_{ad}=d_{bc}.
\]

Their intervals are

\[
\begin{aligned}
\max(b-a,d-c)&\le x\le a+b,\\
\max(c-a,d-b)&\le y\le a+c,\\
d-a&\le z\le\min(a+d,b+c).
\end{aligned} \tag{9}
\]

Both the lower endpoints and the upper endpoints are ordered from the
first interval to the third. Sorting a feasible triple of denominators
in increasing order therefore preserves (9). To check this, swap any
inverted pair `x_i>x_j` with interval indices `i<j`: the ordered lower
bounds give `x_j>=L_j>=L_i`, the ordered upper bounds give
`x_i<=U_i<=U_j`, and the other two bounds follow from `x_j<x_i`.
Repeated swaps sort the triple. Its reciprocal sum and sum of squares
are unchanged.

At any pivot, the increasingly sorted three singleton numerator
coefficients dominate `(b,c,d)` componentwise. They are respectively

\[
(b,c,d),\quad(b,c,d),\quad(c,c,d),\quad(d,d,d)
\]

at pivots of weights `a,b,c,d`. Rearrangement says that pairing the
increasing numerator list with the increasing denominator list minimizes
the reciprocal sum. Thus every singleton is at least

\[
\frac b{x'}+\frac c{y'}+\frac d{z'},
\]

where `x'<=y'<=z'` is the sorted feasible denominator triple. This proves
the following exact reduction.

**Ordered singleton target.** It suffices to establish

\[
\boxed{\frac b x+\frac c y+\frac d z\ge\frac52} \tag{10}
\]

for

\[
\begin{gathered}
0\le a\le b\le c\le d\le\tfrac12,\quad a+b+c+d=1,\\
0<x\le y\le z,\quad\text{the bounds (9)},\\
x^2+y^2+z^2=a^2+b^2+c^2+d^2,\qquad
1/x+1/y+1/z\ge10.
\end{gathered} \tag{11}
\]

Sections 5–7 establish (10), using the exact boundary arguments in
[`reciprocal_cut_boundary.md`](reciprocal_cut_boundary.md).

## 5. Two complete weight families

### 5.1. Three minimum weights equal

Suppose the sorted weights are `(a,a,a,d)`, with `d=1-3a`. Every pair
denominator is at most `2a`. Write their increasing rearrangement as
`x<=y<=z`. The ordered singleton is

\[
F=aR+\frac{1-4a}{z}. \tag{12}
\]

If `z<=2/5`, (4) and `a<=1/4` imply

\[
F\ge10a+\tfrac52(1-4a)=\tfrac52.
\]

If `z>2/5`, the cap `z<=2a` implies `a>1/5`. On
`1/5<a<=1/4`, the polynomial `12a^2-6a+1` decreases, so

\[
x^2+y^2=12a^2-6a+1-z^2<\frac3{25}<\frac18.
\]

The elementary inequality
`1/x+1/y>=sqrt(8/(x^2+y^2))` therefore gives `1/x+1/y>8`.
Using the cap on `z` again,

\[
F>8a+\frac{1-3a}{2a}
=8a+\frac1{2a}-\frac32\ge\frac52. \tag{13}
\]

The last step is AM–GM. This proves (10) for this entire family under
the reciprocal-sum hypothesis.

### 5.2. Two equal pairs

Suppose the sorted weights are `(a,a,c,c)`, with `a<=c`, and the
denominator joining the two `a` weights is `x<=2a`. The other two
denominators have squared sum `2(a^2+c^2)-x^2`, so

\[
F\ge\frac a x+
\frac{\sqrt8\,c}{\sqrt{2(a^2+c^2)-x^2}}. \tag{14}
\]

Set `t=x/a`, `r=a/c`, so `0<t<=2`, `0<r<=1`. The right side becomes

\[
\frac1t+\frac{\sqrt8}{\sqrt{2+r^2(2-t^2)}}. \tag{15}
\]

If `t>=sqrt(2)`, the denominator of the second term is at most
`sqrt(2)`, giving `1/t+2>=5/2`. If `t<=sqrt(2)`, that denominator is at
most `sqrt(4-t^2)`. The elementary Holder inequality

\[
\left(\frac A u+\frac B v\right)^2(u^2+v^2)
\ge(A^{2/3}+B^{2/3})^3
\]

with `A=1`, `B=sqrt(8)`, `u=t`, `v=sqrt(4-t^2)` gives a bound
`3sqrt(3)/2>5/2`. This proof does not need (4).

The weight-zero endpoint follows from Section 6, so the family is
covered with weak weight inequalities as well.

## 6. Weight-boundary and vanishing-denominator cases

If `a=0` and the denominators are positive, the direct lower and upper
bounds force `x=b`, `y=c`, `z=d`. Hence `F=3`.

If `d=1/2`, then `a+b+c=1/2`, and the complementary lower and direct
upper pair bounds force

\[
x=a+b,\quad y=a+c,\quad z=b+c.
\]

Direct factorization yields

\[
F-\frac52
=\frac{(a-b)(a-c)(2a+b+c)}
 {2(a+b)(a+c)(b+c)}\ge0. \tag{16}
\]

No reciprocal-sum hypothesis is needed in either case.

There is also no hidden violating limit at a zero denominator. In the
ordered domain only `x` can be the first denominator to tend to zero.
If `F` stays bounded, its term `b/x` forces `b` and hence `a` to tend to
zero. The lower bound `x>=d-c` and the weight sum then force
`c,d->1/2`; the bounds (9) force `y,z->1/2`. Finally,

\[
\frac b x\ge\frac b{a+b}\ge\frac12,
\qquad \frac c y\longrightarrow1,
\qquad \frac d z\longrightarrow1.
\]

Thus `liminf F>=5/2`. These statements handle the compactness endpoints
needed in the minimization proof that follows.

## 7. Multiplier reduction to one upper-cap family

It is useful to avoid artificial order constraints while differentiating.
Fix a minimum-weight pivot `a`, and let its three other weights be
`B_i>=a` with denominators `x_i`. The unsorted objective is
`F=sum B_i/x_i`. Sections 3–4 permit its ordered representative, but
variations across ties among the `B_i` remain permissible in this
unsorted formulation.

Suppose, for a contradiction to (10), that its infimum is less than
`5/2`. Take a minimizing sequence with objective bounded above by a
constant strictly below `5/2`. The weights and denominators lie in a
bounded box. Section 6 excludes a zero-denominator limit, a zero minimum
weight, or a weight `1/2`. Passing to a convergent subsequence therefore
gives an attained minimum with positive weights and denominators and
all weights strictly below `1/2`.

This ordered minimizer also minimizes the unsorted minimum-pivot problem.
Indeed, any unsorted feasible point can first have its three nonpivot
indices relabeled by weight and then have its denominators sorted by
Section 4, without increasing its objective. Hence the two infima are
equal. Variations breaking an artificial order tie are consequently
available. In contrast, a true minimum-weight tie `B_i=a` can be fixed
as an equality; eliminate all such repeated variables before taking
derivatives. All remaining weight inequalities are then strict locally.

At the resulting local minimum use the Fritz John multiplier rule. No
constraint qualification is needed: a nonnegative multiplier `theta`
is allowed on the objective. With no active pair cap, write

\[
L=\theta F+\lambda\left(a+\sum_iB_i-1\right)
 +\eta\left(a^2+\sum_i B_i^2-\sum_i x_i^2\right)
 -\nu\left(\sum_i1/x_i-10\right),
\qquad k=-2\eta,
\]

where `theta,nu>=0`, `nu(R-10)=0`, and the multipliers are not all zero.
If `B_i>a` and both variables `B_i,x_i` occur in no active pair-bound
constraint, their two derivative equations give

\[
\frac\theta{x_i}=-\lambda+kB_i,\qquad
\theta B_i-\nu=kx_i^3. \tag{17}
\]

For two such free pairs, subtraction gives

\[
\theta^2\left(\frac1{x_i}-\frac1{x_j}\right)
=k^2(x_i^3-x_j^3). \tag{18}
\]

The left and right sides have opposite signs unless `x_i=x_j`, provided
`theta,k` are not both zero. If both were zero, a free denominator
equation would give `nu=0` and a free weight equation would give
`lambda=0`, contradicting nontriviality. Thus `x_i=x_j`. The equations
then give `B_i=B_j`, using the second equation if `theta>0` and the first
if `k!=0`. The conclusion applies also to abnormal multiplier points
with `theta=0` and to points with `R=10`.

When no pair bound is active, (18) leaves the following candidate
families according to the number of weights tied to the minimum: all
three nonpivot weights equal; two equal pairs; three minimum weights
equal; or all four weights equal. The latter three are covered by
Section 5. For the first, `B_1=B_2=B_3=b`, `x_1=x_2=x_3`, and

\[
F=\frac{3b}{\sqrt{b^2+a^2/3}}
\ge\frac{3\sqrt3}{2}>\frac52.
\tag{19}
\]

Hence a violating minimizer must lie on a pair bound. All lower pair
bounds are excluded by
[`reciprocal_cut_boundary.md`](reciprocal_cut_boundary.md).

Two distinct denominator upper caps force a weight-boundary case.
Relabel their chosen pairs as `x=A+B` and `y=A+C`. The squared identity
gives `z^2=D^2-2A(B+C)-A^2`. Since `z>=|D-A|` and `A>0`, one obtains
`D>=A+B+C`. The reverse inequality follows from the pair bounds, so
`D=1/2`, already excluded.

If instead both complementary upper caps of one denominator hold, say
`z=a+d=b+c`, the squared identity gives

\[
x^2+y^2=(b-a)^2+(c-a)^2.
\]

The lower bounds force `x=b-a`, `y=c-a`, again excluded. Relabeling gives
the same conclusion for either other denominator. Thus exactly one
upper pair constraint can be active at a violating minimizer.

For a single active direct upper cap, say `x_1=a+B_1`, with both other
nonpivot weights strictly above `a` and their pair bounds inactive,
eliminating `x_1` preserves (17)–(18) for the other two pairs. Thus
`B_2=B_3=c`, `x_2=x_3=s`, and the squared identity reads
`s^2=c^2-a B_1`. It follows that

\[
F=\frac{B_1}{a+B_1}+\frac{2c}{s}\ge\frac12+2=\frac52.
\tag{20}
\]

This suffices for all direct-cap minimizing strata. If only `a` is a
minimum weight, the two other nonpivot weights are free. If `a=b` and
the direct cap is `x=a+b`, the same is true of `c,d`. If `a=b` and the
cap is `y=a+c`, then `y<=z<=b+c=y`, producing a second upper cap. If
`a=b` and the cap is `z=a+d`, then `a+d<=b+c=a+c`, so `c=d` and the
two-equal-pair theorem applies. Three minimum weights equal were already
settled in Section 5.

It remains to consider the single opposite cap `z=b+c`. If `b,c>a`,
eliminate `z`. The derivative equations in `b,c` are

\[
\frac\theta x=-\lambda-kc+
 \frac{\theta d-\nu}{(b+c)^2},\qquad
\frac\theta y=-\lambda-kb+
 \frac{\theta d-\nu}{(b+c)^2}.
\]

Their difference, together with the free `x,y` denominator equations,
again yields (18). Thus `b=c` and `x=y` even with abnormal multipliers.
This symmetric branch is settled as follows. Scale `b=c=1`, put
`a=p<=1`, `d=q>=1`, and

\[
x=y=t=\sqrt{(p^2+q^2-2)/2},\qquad z=2.
\]

Then

\[
F=2/t+q/2,\qquad R=(p+q+2)(2/t+1/2),
\quad q\le p+2\le3.
\]

For `q>=2`, a strict violation `F<5/2` would imply

\[
R<(p+q+2)(6-q)/2
\le(q+3)(6-q)/2\le10,
\]

contrary to (4); the final quadratic decreases on `[2,3]`. For
`1<=q<=2`, one has `t^2<=(q^2-1)/2`. The polynomial
`(q^2-1)(5-q)^2` increases on `[1,2]` and is at most `27<32`.
Consequently `t<4/(5-q)`, giving `F>5/2` directly.

Any violation of (10) would therefore have a minimizing representative
in the last family

\[
\boxed{a=b<c\le d,\qquad z=b+c,} \tag{21}
\]

with all lower pair bounds strict and no other upper cap active. But
Section 5 of
[`reciprocal_cut_boundary.md`](reciprocal_cut_boundary.md) proves
`F>=5/2` throughout (21): its large-ratio part follows by an
unconditional endpoint monotonicity argument, and its compact part by a
reciprocal-bound split and a displayed positive polynomial identity.
This contradicts the assumed violating minimum. The ordered singleton
inequality (10) is proved.

### Completion for every cut and every height vector

Section 4 now supplies every singleton. Section 3 supplies every triple,
and Section 2 supplies the doubles and the full cut. This proves the
fifteen-cut theorem under `R>=10`.

For actual normals, each original or swapped balancing vector has norm
one, so its evaluation gives a valid pair lower bound. Let `B(h)` be the
sum of the maxima of those two bounds over the six pairs. A pair's
numerator is

\[
\min(\alpha_i,\alpha_j)(h_i+h_j)
 +|\alpha_i-\alpha_j|\max(h_i,h_j).
\]

Order the heights decreasingly as `h_pi(1)>=...>=h_pi(4)>=0`, set
`h_pi(5)=0`, and let `S_k={pi(1),...,pi(k)}`. The displayed formula
gives the exact finite decomposition

\[
B(h)=\sum_{k=1}^4
 (h_{\pi(k)}-h_{\pi(k+1)})F(S_k)
\ge\frac52\sum_{k=1}^4
 k(h_{\pi(k)}-h_{\pi(k+1)})
=\frac52\sum_i h_i.
\]

Since `Q>=B(h)`, this proves the asserted all-height geometric region.
The nearest-closed-face normal construction then gives the actual
closed-edge/closed-face inequality for tetrahedra whose normalized
balancing data satisfy `R>=10`.

### What the unrestricted problem still requires

The theorem leaves normal configurations with `R<10`. By (2), any such
configuration has

\[
\frac1d+\frac4{1-d}\le R<10
\]

for each of its three denominators `d`. Factoring the resulting quadratic
gives the strict bounds

\[
\boxed{\frac15<d_{12},d_{13},d_{14}<\frac12.}
\]

Also `R*(d_12+d_13+d_14)>=9`, so their sum exceeds `9/10`.
These are necessary conditions for any remaining counterexample, not a
proof of the unrestricted inequality. The previously proved
normal-enclosure boundary theorem and the additional regions below
remain available inside this range.

## 8. An explicit near-antipodal all-height theorem

Here no scalar conjecture is needed. Let `u_1,...,u_4` be any four unit
Euclidean vectors, let `h_i>=0`, and let `q_ij` be the least norm of a
point satisfying `u_i dot z>=h_i`, `u_j dot z>=h_j`, with value infinity
if the intersection is empty. Write `Q=sum q_ij`, `H=sum h_i`.

For nonnegative coefficients `lambda,mu`, the elementary dual bound is

\[
\|\lambda u_i+\mu u_j\|\le1
\quad\Longrightarrow\quad
q_{ij}\ge\lambda h_i+\mu h_j. \tag{22}
\]

**Theorem.** If some pair satisfies `u_i dot u_j<=-23/25`, then

\[
Q\ge\frac52H. \tag{23}
\]

**Proof.** Give each endpoint of the indicated pair coefficient `5/2`.
This is admissible because

\[
\left\|\tfrac52u_i+\tfrac52u_j\right\|^2
=\tfrac{25}{2}(1+u_i\cdot u_j)\le1.
\]

Give both endpoints of the complementary pair coefficient `1/2`;
the triangle inequality makes that certificate admissible. On each of
the four cross pairs, give coefficient one to its endpoint in the
complementary pair and zero to the other endpoint. Every index now
receives total coefficient exactly `5/2`. Summing (22) proves (23).

The theorem is independent of enclosure, dimension, and the four
heights. In the tetrahedral application it proves the desired actual
edge/closed-face bound whenever the enclosing nearest-face normals
contain such a pair. The threshold is an exact rational sufficient
condition, not a claimed optimal threshold.

## 9. A small balancing weight with an obtuse star

**Theorem.** Suppose the four unit normals have a positive balancing
relation `sum alpha_i u_i=0`. If an index `p` satisfies

\[
u_p\cdot u_i\le0\quad(i\ne p),\qquad
0<\alpha_p\le\tfrac15\min_{i\ne p}\alpha_i,
\tag{24}
\]

then `Q>=(5/2)H` for every nonnegative height vector.

**Proof.** Normalize the balance arbitrarily, put `a=alpha_p`, and let
the other three weights be `b,c,d`. If a pair norm vanishes, the normals
include an antipodal pair and Section 8 applies. Otherwise use the
swapped-balance unit certificate on each of the three core pairs not
containing `p`.

For a fixed core index, denote the two other core weights by `b,c`.
Opposite-pair equality and (24) bound its core coefficient from below by

\[
\frac b{\sqrt{a^2+c^2}}+
\frac c{\sqrt{a^2+b^2}}
\ge\frac5{\sqrt{26}}\left(\frac bc+\frac cb\right)
\ge\frac{10}{\sqrt{26}}>\frac{39}{20}. \tag{25}
\]

The strict rational comparison follows on squaring from
`40000>26*1521=39546`.

On each of the three star pairs, give coefficient `5/6` to `p` and
coefficient `11/20` to the other index. Since their inner product is
nonpositive, each star coefficient vector has squared norm at most

\[
\left(\frac56\right)^2+
\left(\frac{11}{20}\right)^2
=\frac{3589}{3600}<1. \tag{26}
\]

The pivot receives coefficient `3*(5/6)=5/2`. Every other index receives
strictly more than `39/20+11/20=5/2` by (25). Summing the six pair
certificates proves the theorem.

This is a whole region of positive enclosing normal configurations,
with arbitrary heights. The core angles are unrestricted; only the
three angles incident to the small-weight pivot must be nonpositive.
It supplies an explicit certificate, but it does not establish that
every positive normal configuration admits a suitable pivot.
