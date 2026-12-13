# Independent challenge and a pivot-certificate reduction

**Update, 2026-12-13: the fixed-core scalar lemma in Section 1 is false.**
An exact full-rank example with a uniquely smallest pivot is proved in
[`certificate_counterexamples.md`](certificate_counterexamples.md). Its three individual star deficits are
feasible, but their total pivot capacity is strictly below `5/2`. That note
also repairs the example by changing the core certificates, so it does
not refute the geometric inequality. The proposal below is retained as a
failed route, not as an outstanding lemma that can still be proved.

Research note, 2026-12-12. The unrestricted `5/2` lower bound is **not
proved in this note**. The exact reduction below isolates a more structured
candidate certificate. Numerical exploration is discovery evidence only.
No Lean compilation, build, or external proof certificate was used.

## 1. The repaired dual certificate

Let the enclosing unit normals have a positive balancing relation

\[
\sum_{i=1}^4\alpha_i u_i=0,\qquad \alpha_i>0.
\]

Choose a pivot `p` with smallest balancing coefficient. For each pair of
nonpivot indices `i,j`, use the swapped balancing coefficients

\[
\lambda_{ij}=\frac{\alpha_j}{d_{ij}},\qquad
\lambda_{ji}=\frac{\alpha_i}{d_{ij}},\qquad
d_{ij}=\|\alpha_i u_i+\alpha_j u_j\|.
\]

This is an admissible pair dual vector: swapping the two coefficients does
not change its squared norm, since both normals are unit. Each nonpivot
index receives core load

\[
L_i=\sum_{j\ne i,p}\frac{\alpha_j}{d_{ij}}.
\]

The star pair `i,p` must supply at least
`δ_i=max(0,5/2−L_i)` to index `i`. Write `s_i=u_i·u_p`, and suppose
`−1<s_i<1`, as holds in the nondegenerate positive-basis case. The feasible
star coefficients are exactly

\[
\lambda,\mu\ge0,\qquad
\lambda^2+\mu^2+2s_i\lambda\mu\le1.
\]

The largest possible pivot load with `λ≥δ_i` is

\[
M(\delta,s)=
\begin{cases}
(1-s^2)^{-1/2},
 &s<0,\quad \delta\le -s/\sqrt{1-s^2},\\[2mm]
-s\delta+\sqrt{1-(1-s^2)\delta^2},&\text{otherwise}.
\end{cases}
\]

Feasibility requires `δ≤1` when `s≥0`, and
`δ≤1/√(1−s²)` when `s<0`. To derive the formula, solve the ellipse for
`μ`, then maximize the concave function
`−sλ+√(1−(1−s²)λ²)` on `λ≥δ`. Its unconstrained maximum has
`λ=−s/√(1−s²)` when `s<0`; otherwise its maximum is at `λ=0`.

Consequently the following **now-refuted scalar certificate proposal** would
settle the abstract `5/2` inequality for all full-dimensional positive
bases:

> For a smallest-coefficient pivot, all three star deficits are feasible
> and `Σ_{i≠p} M(δ_i,s_i) ≥ 5/2`.

Indeed the six dual vectors would then supply load at least `5/2` to each
height. Summing their six valid lower bounds proves `Q≥(5/2)H`.
This was a sufficient proposal, subsequently refuted by the exact example
linked above. The numerical searches below did not establish it.
Degenerate enclosing configurations require a separate
continuity or boundary argument.

## 2. An exact five-variable scalar domain

Normalize the pivot weight to one. Set

\[
a_i=\alpha_i/\alpha_p\ge1,\quad
s_i=u_i\cdot u_p,\quad
d_i=\|a_i u_i+u_p\|.
\]

There are three nonpivot indices. Opposite pair norms agree, so

\[
d_i^2=a_i^2+1+2a_i s_i,
\qquad L_i=\frac{a_j}{d_k}+\frac{a_k}{d_j}.
\]

The balancing equation gives

\[
\sum_i a_i s_i=-1.
\]

The transverse vectors have lengths
`r_i=a_i√(1−s_i²)` and sum to zero. Therefore their lengths satisfy the
three triangle inequalities. Conversely, if `a_i≥1`, `−1<s_i<1`, the
displayed scalar balance holds, and these three positive lengths form a
triangle, choose planar transverse vectors of those lengths that sum to
zero. Appending axial coordinates `a_i s_i` realizes the required balanced
unit-normal configuration. A strict transverse triangle gives span three.

Thus the geometric input can be represented by five scalar parameters,
with a planar triangle condition replacing the four-by-four Gram
positive-semidefiniteness constraint. Equivalently use axial coordinates
`z_i=a_i s_i`, with `Σz_i=−1`, and transverse lengths `r_i`:

\[
a_i=\sqrt{r_i^2+z_i^2},\qquad
d_i=\sqrt{r_i^2+(z_i+1)^2}.
\]

For rank-two configurations the transverse triangle is degenerate.

## 3. Why the transverse triangle condition cannot be dropped

The constraints `a_i≥1`, `|s_i|≤1`, `Σa_i s_i=−1`, and even the polygon
inequalities on the four balancing weights are insufficient for the
candidate lemma. Consider the exact scalar data

\[
(a_1,a_2,a_3)=(1,1,3),\qquad
(s_1,s_2,s_3)=(0,0,-1/3).
\]

Then `(d_1,d_2,d_3)=(√2,√2,2√2)`, and `a_3=a_1+a_2+1` satisfies the
largest polygon constraint. But

\[
L_3=\sqrt2,\qquad
\delta_3=\frac52-\sqrt2>
\frac{3}{2\sqrt2}=
\frac1{\sqrt{1-s_3^2}}.
\]

The strict comparison is equivalent to `5√2>7`, hence to `50>49`.
The third star is infeasible. These data cannot arise from actual normals:
their transverse lengths are `(1,1,2√2)`, which violate the triangle
inequality. This refutes the scalar relaxation, not the geometric target
or the candidate lemma with its full geometric hypotheses.

## 4. Pivot selection matters

An arbitrary pivot cannot replace the smallest-coefficient choice. Take
an equilateral enclosing planar triple and a perpendicular fourth normal,
with balancing weights `(1/3,1/3,1/3,0)` and heights `(1,1,1,2)`.
If the pivot is the first normal, the three core dual supports and three
full star supports sum to

\[
10+\sqrt5<\frac{25}{2}=\frac52\sum_i h_i.
\]

Here the two core mixed pairs contribute two each, the core equilateral
pair contributes two, and the star contributes `2+2+√5`.
Thus this restricted certificate fails for that pivot. The perpendicular
fourth normal is the smallest-coefficient pivot and does not have this
obstruction. A small positive tilt retains the strict failure of the
wrong-pivot certificate.

## 5. Discovery evidence and its limits

Four full eight-parameter searches of the original abstract pair-distance
ratio approached the known two-positive-height limit from above, without
finding a value below `5/2`.

The repaired core/star certificate was examined separately. One thousand
random positive bases and a two-opposite-pairs symmetric grid did not
produce a basis for which every pivot failed. Five hundred further bases
did not refute the smallest-coefficient choice. The stronger fixed
all-swapped core allocation above survived two thousand random bases.
Four direct searches of that fixed certificate approached a pivot load
of approximately `2.500001684`, with one deficit approaching `1/2` and the
other two approaching zero.

The subsequent exact full-rank counterexample refutes the fixed
all-swapped core allocation despite these earlier numerical observations.
None of these searches bounds the whole parameter domain, verifies a
universal inequality, or certifies optimality. Their role is to select the
explicit scalar lemma for further analytic work. The main conclusion of
this note is the exact reduction and the exact obstruction to dropping
its transverse geometry.

## 6. Two elementary regions of the one-deficit case

Suppose only one core deficit is positive. Each zero-deficit star can
supply pivot coefficient at least one by taking `(λ,μ)=(0,1)`. It is
therefore enough that the remaining star supply at least `1/2`.

Two conditions establish this directly:

- If `δ≤1/2`, take `(λ,μ)=(δ,1−δ)`. The triangle inequality makes this
  feasible, and `μ≥1/2`.
- If `s≤−1/√5` and the deficit is feasible, then `M(δ,s)≥1/2` for every
  such deficit. The optimized upper boundary is nonincreasing after its
  maximum and ends at `λ=1/√(1−s²)`, with pivot coefficient
  `−s/√(1−s²)≥1/2`.

Thus the unresolved one-deficit region has `δ>1/2` and `s>−1/√5`, in
addition to the unresolved task of establishing feasibility from geometry.
For this region, the test

\[
\delta^2+\frac14+s\delta\le1
\]

would suffice. For negative `s`, its failure alone does not imply
`M<1/2`: the feasible coefficient ellipse is not closed under independently
decreasing both nonnegative coordinates.

A tempting stronger geometric estimate is false. Take pivot weight one,
one core weight `a=5/2`, and `u_i·u_p=−13/20`. Set both other core weights
to one and their common unit normal to
`−((5/2)u_i+u_p)/2`. The balance is exact because
`||(5/2)u_i+u_p||²=4`. For the distinguished core index,

\[
L_i=2\sqrt{8/21}<1+\sqrt{7/40}
=1+\sqrt{(1+s_i)/2}.
\]

Hence the proposed general inequality `L_i≥1+√((1+s_i)/2)` cannot be used
to close the one-deficit argument. Strict failure persists after small
full-dimensional perturbations. It does not refute the repaired
certificate, since the negative star angle supplies ample pivot load.

There is also an exact full-rank example with a uniquely smallest pivot.
Use the balanced vectors

\[
Y_p=(0,0,1),\qquad
Y_i=(\sqrt{231}/8,0,-13/8),\qquad
Y_j,Y_k=(-\sqrt{231}/16,\ \pm1/2,\ 5/16).
\]

Their sum is zero, and their lengths are respectively
`1,5/2,√5/2,√5/2`. Normalize them to obtain the unit normals and balancing
weights. The distinguished dot product is still `−13/20`, and now

\[
L_i=\sqrt{40/23}<\frac75<1+\sqrt{7/40}.
\]

The first comparison follows from `1000<1127`, and the second from
`7/40>4/25`. The vectors span three dimensions.

## 7. Further exact geometric structure

The scalar domain also obeys the inexpensive opposite-pair triangle
conditions

\[
|a_j-a_k|\le d_i\le a_j+a_k.
\]

These follow from `a_j u_j+a_k u_k=−a_i u_i−u_p`. They exclude the scalar
counterexample in section 3, whose `d_3=2√2` exceeds `a_1+a_2=2`.
They should not be silently equated with the full transverse triangle
condition. Searches on the larger domain retaining these inequalities
did not find a failed certificate, but no proof on that larger domain is
supplied.

Another useful exact parametrization starts from any four balanced vectors
and writes

\[
Y_i=S-2X_i\quad(i=1,2,3),\qquad
Y_p=-S,\qquad S=X_1+X_2+X_3.
\]

Then `d_i=2||X_i||`. The smallest-pivot condition `||Y_i||≥||S||` is
equivalent to

\[
X_i\cdot(X_j+X_k)\le0.
\]

Consequently, if the three cross inner products are `p,q,r`, then
`p+q≤0`, `p+r≤0`, and `q+r≤0`: at most one of the three cross inner
products is positive. This is an exact reduction of the geometric
hypotheses, not a proof of the remaining star-capacity inequality.
