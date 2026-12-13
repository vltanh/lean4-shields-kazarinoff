# A bounded scalar reduction for three positive heights

Research note, 2026-12-13. The unrestricted `5/2` inequality and the entire
actual facet-observation case remain unproved. This note proves an exact,
nonsymmetric exclusion inside a necessary-condition relaxation. There is
no numerical premise, and no Lean compilation or elaboration was run.

The excluded region is `max r_i >= 5/3` **after** a scalar contraction
that makes `sum r_i = kappa`. It is not an unconditional bound on the
uncontracted tilts of a geometric stationary configuration.

## 1. The scalar constraints

Let

\[
r_i>0,\qquad w_i>0,\qquad \sum_{i=1}^3w_i=1,
\qquad x_i=\sqrt{1+r_i^2},\qquad c_i=x_i^{-1}.
\]

Define

\[
g_i=\frac{w_i}{r_i^2x_i},\qquad
H=\sum_i g_i,\qquad
S=\sum_i\frac{w_i}{r_i^2}=\sum_i x_i g_i,
\qquad
M(g)=\sum_{i<j}\max(g_i,g_j).
\]

The constraints used in the exclusion are

\[
x_i\le\kappa\le\frac52,\qquad
\sum_i r_i\ge\kappa,
\tag{1}
\]

\[
\frac{w_i}{r_i}\le
\frac{w_j}{r_j}+\frac{w_k}{r_k}
\quad(\{i,j,k\}=\{1,2,3\}),
\tag{2}
\]

and

\[
S+M(g)\le\kappa H.
\tag{3}
\]

Non-strict triangle inequalities are allowed in (2). Since `x_i>1` and
`M(g)>=H`, (3) implies `kappa>2`.

The enhanced Gram comparison condition, which is useful for the remaining
case but is **not needed for the exclusion below**, is

\[
D_i=2w_i-1+\kappa c_i^3>0,
\qquad
\sum_i\frac{w_i}{D_i}\le1.
\tag{4}
\]

Its weaker quadratic consequence is

\[
\kappa\sum_iw_ic_i^3\ge
2\left(1-\sum_iw_i^2\right).
\tag{5}
\]

## 2. Where these premises come from

The stationary system in
[`global_halfspace_closure.md`](global_halfspace_closure.md) applies to a
full-rank positive normal basis, with three positive heights and one zero
height, when the pair distances have the two-active formula. Write
`u_4=p`, `h_4=0`, and

\[
u_i=(c_i v_i,-t_i),\qquad
t_i>0,\quad c_i=\sqrt{1-t_i^2},\quad
r_i=\frac{t_i}{c_i},\quad x_i=\frac1{c_i}.
\]

Here the planar unit vectors `v_i` positively enclose zero. The balancing
coefficients satisfy

\[
\sum_i\alpha_i u_i+\alpha_4p=0,
\qquad
\alpha_4=\sum_i\alpha_i t_i.
\]

Set

\[
w_i=\frac{\alpha_it_i}{\alpha_4}.
\]

Then `sum w_i=1`. The transverse balancing lengths are

\[
\beta_i=\alpha_ic_i=\alpha_4\frac{w_i}{r_i},
\]

so positive planar enclosure gives the strict version of (2).

The rank-one stress equation on the pivot pair is

\[
\frac{h_it_i}{c_i^3}=\tau\alpha_i\alpha_4,
\qquad \tau>0.
\]

Consequently, with `K=tau alpha_4^2>0`,

\[
h_i=K\frac{w_i}{r_i^2x_i}=Kg_i.
\tag{6}
\]

The exact pivot-pair distance is `h_i/c_i`. Its outgoing height derivative
at the positive height is `x_i`. Since the other two outgoing derivatives
are positive and their row sum is `kappa`, one has `x_i<kappa`.

The derivative in the zero-height coordinate is `sum r_i`. Thus
`sum r_i>=kappa` is the KKT condition for a local minimum in the **full
nonnegative height domain**. It is not required at a minimum constrained
only to `h_4=0`.

Finally every core pair distance is at least `max(h_i,h_j)`. Since
`Q=kappa sum h_i`, the exact pivot distances and (6) give (3).

For completeness, remove the three pivot-pair contributions from the
stationary Gram identity. They subtract `h_i x_i^3` from its first three
diagonal entries. On each remaining core edge, replace the vector
`lambda_ij e_i + lambda_ji e_j` in its positive rank-one contribution by
`lambda_ij e_i - lambda_ji e_j`. The sum is still positive semidefinite;
its diagonal entries are unchanged and its off-diagonal entries are now
`-tau alpha_i alpha_j`. Normalizing by the positive diagonal factors
`sqrt(tau) alpha_i` gives

\[
\operatorname{diag}\left(\frac{D_i}{w_i}\right)-\mathbf1\mathbf1^T
\succeq0.
\]

This proves (4). Testing it on the vector `w` proves (5), because its
quadratic form there is

\[
\kappa\sum_iw_ic_i^3-2+2\sum_iw_i^2.
\]

### Scope for actual edges

These premises follow directly for the full-rank halfspace or supporting-line
stationary system just described. They also apply to an actual closed-edge
stationary candidate when its local first variations coincide with those
of the supporting-line distances; a sufficient condition is that all six
supporting-line feet lie in the relative interiors of their actual edges.

For a closest point that is an endpoint while the unconstrained line foot
lies outside the segment, the actual edge-distance derivatives differ.
The rank-one pair stress and hence (6) cannot simply be assumed in that
case. The present note does not classify those actual endpoint strata.

## 3. Contraction to equality in the zero-row condition

**Lemma.** Any tuple satisfying (1)--(3) can be replaced by another tuple
satisfying the same conditions and `sum r_i=kappa`. Conditions (4) and
(5), if imposed, are preserved as well.

**Proof.** Keep `kappa,w` fixed and put

\[
\lambda=\frac{\kappa}{\sum_i r_i}\in(0,1],
\qquad r_i'=\lambda r_i.
\]

The secants decrease, and all three transverse lengths `w_i/r_i` are
multiplied by the same factor. Thus the row bounds and triangle conditions
are preserved. The new radii have sum `kappa`.

To check (3), set `b_i=w_i/r_i^2` and

\[
z_i=\frac{b_i}{\sqrt{1+r_i^2}}=g_i,
\qquad
z_i'=\frac{b_i}{\sqrt{1+\lambda^2r_i^2}}\ge z_i.
\]

After multiplying the new baseline inequality by `lambda^2`, it becomes

\[
\sum_i b_i+M(z')\le\kappa\sum_i z_i'.
\]

For nonnegative coordinate increments,

\[
M(z')-M(z)\le2\sum_i(z_i'-z_i),
\]

because each coordinate belongs to exactly two pairs and a pair maximum
increases by at most the sum of its two coordinate increments. Therefore
the old baseline and `kappa>=2` prove the new one. No preservation of the
height ordering is needed.

The values `c_i^3` increase under the contraction. Thus the positive
denominators in (4) increase, its left-hand side decreases, and the
left-hand side of (5) increases. This proves all assertions. ∎

This is a contraction of the **scalar relaxation**. It need not preserve
all geometric stationary equations, which are not required for this
necessary-condition argument.

## 4. Exact exclusion of a large normalized radius

**Theorem.** There is no tuple satisfying (1)--(3), with
`sum r_i=kappa`, for which `max r_i>=5/3`.

**Proof.** Relabel the large radius as

\[
R=r_1\ge\frac53,\quad a=r_2,\quad b=r_3,
\quad X=\sqrt{1+R^2},\quad
Y=\sqrt{1+a^2},\quad Z=\sqrt{1+b^2}.
\]

Write

\[
s=a+b=\kappa-R\le\frac56,
\qquad \delta=\kappa-X\ge0,
\qquad C=\frac{\delta}{RX}.
\]

Put `h_i=g_i>0`. The first triangle condition is exactly

\[
h_1RX\le h_2aY+h_3bZ.
\tag{7}
\]

Independently of the height ordering,

\[
M(h)\ge h_2+h_3+\max(h_2,h_3)
=\frac32(h_2+h_3)+\frac12|h_2-h_3|.
\]

Using (7) to bound the term `-delta h_1` gives

\[
S+M(h)-\kappa H
\ge A h_2+B h_3+\frac12|h_2-h_3|,
\tag{8}
\]

where

\[
A=(1-Ca)Y+\frac32-\kappa,
\qquad B=(1-Cb)Z+\frac32-\kappa.
\]

We prove `A+B>0` and `A,B>=-1/6`.

### The rational estimates

The row bound `X<=kappa` gives

\[
1\le\kappa^2-R^2\le\frac{125}{36}.
\]

Hence

\[
\frac{\delta}{s}
=\frac{\kappa^2-R^2-1}{\kappa^2-R^2}
  \frac{\kappa+R}{\kappa+X}
\le\frac{89}{125}.
\]

Also

\[
RX\ge\frac{5\sqrt{34}}9>\frac{29}9,
\]

where the last comparison follows from `34>(29/5)^2`. Therefore

\[
\frac Cs<\frac{801}{3625}<\frac{72}{325}.
\tag{9}
\]

In particular, `s<=5/6` implies `C<1/5`. Put

\[
Y_0=\sqrt{1+s^2/4}\le\frac{13}{12}.
\]

Then (9) yields

\[
C<\frac{s}{2Y_0(Y_0+1)}.
\tag{10}
\]

### Concavity, without a symmetry assumption

For `0<=z<=s`, define

\[
f(z)=(Cz-1)\sqrt{1+z^2}.
\]

Its second derivative is

\[
f''(z)=\frac{Cz(3+2z^2)-1}{(1+z^2)^{3/2}}<0,
\]

because

\[
Cz(3+2z^2)\le
\frac15\frac56\left(3+2\frac{25}{36}\right)
=\frac{79}{108}<1.
\]

Thus `f(a)+f(b)<=2f(s/2)`. We are using concavity for arbitrary `a,b`,
not assuming that they are equal. It follows that

\[
A+B\ge3-2\kappa+(2-Cs)Y_0.
\]

By (10) and `s^2=4(Y_0^2-1)`,

\[
CsY_0<2(Y_0-1),
\qquad (2-Cs)Y_0>2.
\]

Consequently

\[
A+B>5-2\kappa\ge0.
\]

Moreover `Ca,Cb<=1/6`, so `Y,Z>=1` and `kappa<=5/2` give
`A,B>=-1/6`.

If `h_2>=h_3`, the right-hand side of (8) is

\[
\left(A+\frac12\right)(h_2-h_3)+(A+B)h_3>0.
\]

If `h_3>=h_2`, use the corresponding expression with `B`. Both contradict
(3). ∎

## 5. What remains open

Combining the contraction lemma and the theorem, any counterexample to
the scalar necessary-condition implication can be sought with

\[
\sum_i r_i=\kappa,\qquad 0<r_i<\frac53.
\]

The implication from (1)--(4), or even from (1)--(3) and the weaker
quadratic condition (5), to `kappa>5/2` is not proved in this remaining
region. No symmetry reduction for that region is asserted.

For fixed radii, the transverse-triangle constraints and the baseline
are linear inequalities in `w`: the baseline uses the six linear forms
`2g_i+g_j`, whose maximum is `M(g)`. The expression

\[
2\sum_iw_i^2+\kappa\sum_iw_ic_i^3-2
\]

is convex in `w`, so its maximum over the resulting closed feasible
polygon occurs at a vertex. This gives a finite algebraic route for the
weaker condition, but the needed inequalities at those vertices are still
open. Endpoint-active actual edges and a point constrained only to a
facet also require the separate geometric qualifications in Section 2.

## 6. Exact rational surrogates and the uncompiled scalar draft

The bounded scalar problem can be weakened to a problem involving rational
functions only. This is a reduction, not a proof of its remaining positivity
claim.

For `x>=0`, define

\[
L_7(x)=\frac{64+112x+56x^2+7x^3}{64+80x+24x^2+x^3},
\qquad
U_{2,3}(x)=\frac{160+96x+6x^2}{160+336x+210x^2+35x^3}.
\]

All displayed numerators and denominators are positive. If `N_7,D_7`
are the numerator and denominator of `L_7`, and `N_U,D_U` those of
`U_{2,3}`, the exact polynomial identities are

\[
(1+x)D_7(x)^2-N_7(x)^2=x^7,
\]

\[
(1+x)^3N_U(x)^2-D_U(x)^2=x^6(36x+35).
\]

Comparison of nonnegative squares consequently proves

\[
0<L_7(x)\le\sqrt{1+x},
\qquad
(1+x)^{-3/2}\le U_{2,3}(x).
\tag{11}
\]

Set

\[
\widehat g_i=\frac{w_i}{r_i^2L_7(r_i^2)}\ge g_i.
\]

The same maximum-sum estimate used in Section 3 gives

\[
S+M(\widehat g)\le\kappa\sum_i\widehat g_i
\tag{12}
\]

whenever the original baseline holds and `kappa>=2`: the fixed star sum
`S=sum w_i/r_i^2` is unchanged, while increasing the three coordinates
increases `M` by at most twice their total increment. The weak comparison
condition (5) and the second bound in (11) likewise imply

\[
2\sum_iw_i^2+\kappa\sum_iw_iU_{2,3}(r_i^2)\ge2.
\tag{13}
\]

Thus it would suffice to prove the strict reverse of (13) for positive
`r_i,w_i` satisfying

\[
\sum_iw_i=1,\qquad \sum_i r_i=\kappa,\qquad
\frac94\le\kappa\le\frac52,\qquad 0<r_i<\frac53,
\]

the three transverse triangle inequalities (2), and the rational baseline
(12). **This rational positivity assertion is still open in this work.**
No numerical search or optimizer output supplies a premise for it.

The source-only Lean module
[`SupportThreeScalarAlgebra.lean`](../ShieldsKazarinoff/SupportThreeScalarAlgebra.lean)
drafts complete tactic proofs of the two identities and bounds in (11),
the pair-maximum monotonicity and homogeneity lemmas, the baseline
contraction and normalization algebra, preservation of each transverse
triangle inequality, and the Cauchy derivation of (5). It also drafts the
safe rational-baseline implication (12) and the weighted inverse-cube
comparison used in (13).

For possible shorter certificates, it includes the additional exact bounds

\[
\frac{4+3x}{4+x}\le\sqrt{1+x},
\qquad
(1+x)^{-3/2}\le\frac4{4+6x+x^2}\quad(0\le x\le25/9),
\]

whose squared-comparison remainders are respectively `x^3` and
`x^2(4+4x-x^2)`. These remain optional weaker surrogates.

The module has not been compiled or elaborated. It asserts neither the
remaining rational positivity statement nor the unrestricted sharp
geometric inequality.
