# An exact obstruction to the fixed smallest-pivot certificate

Analytic research note, 2026-12-13. This note refutes the sufficient scalar
lemma proposed in `global_challenge.md`: fixing every core edge at its
swapped balancing-vector certificate need not leave enough capacity at
the smallest pivot. It does **not** refute the geometric `5/2` inequality.
Every comparison below is exact. No numerical search or external verifier
is a premise of the proof; no Lean compilation or build was run.

## 1. A full-dimensional positive basis with a uniquely smallest pivot

Take the four balanced vectors

\[
Y_p=(0,0,1),\qquad
Y_i=(8\sqrt5/9,0,-11/9),
\]

\[
Y_j=(-4\sqrt5/9,1/20,1/9),\qquad
Y_k=(-4\sqrt5/9,-1/20,1/9).
\]

Their sum is zero. Their lengths are

\[
\alpha_p=1,\qquad \alpha_i=7/3,\qquad
\alpha_j=\alpha_k=b=\sqrt{401}/20>1.
\]

Put `u_l=Y_l/alpha_l`. These are unit normals with a strictly positive
balancing relation, and `p` is the uniquely smallest coefficient.
They span three dimensions: `Y_p` supplies the vertical direction,
`Y_i` has nonzero first coordinate, and `Y_j-Y_k` has nonzero second
coordinate. Thus the example is in the full-dimensional positive-basis
stratum, not just a limiting or tied-pivot case.

The three opposite-pair norms are

\[
d_i=\|Y_i+Y_p\|=2,\qquad
d_j=d_k=d=\frac{\sqrt{8009}}{60}.
\]

Indeed `d^2=20/9+1/400=8009/3600`.
The three star inner products are

\[
s_i=-\frac{11}{21},\qquad
s_j=s_k=\frac{20}{9\sqrt{401}}=\frac1{9b}>0.
\]

## 2. The fixed core leaves these deficits

Use the swapped balancing coefficients on all three nonpivot pairs,
exactly as prescribed in `global_challenge.md`. The resulting loads are

\[
L_i=\frac{2b}{d}=\frac{6\sqrt{401}}{\sqrt{8009}},\qquad
L_j=L_k=\frac{7/3}{d}+\frac b2
       =\frac{140}{\sqrt{8009}}+\frac{\sqrt{401}}{40}.
\]

All three loads are below `5/2`. The required star loads are therefore

\[
\delta_i=\frac52-L_i,\qquad
\delta_j=\delta_k=\frac52-L_j.
\]

The following convenient rational bounds suffice:

\[
\frac{37}{32}<\delta_i<\frac76,
\qquad
\frac{43}{100}<\delta_j=\delta_k<\frac49,
\qquad s_j=s_k>\frac{11}{100}.
\tag{1}
\]

For the first pair of bounds, square the positive quantities in

\[
\frac43<L_i<\frac{43}{32}.
\]

They reduce respectively to
`16*8009 < 9*36*401` and `1024*36*401 < 1849*8009`.
Their positive differences are `1780` and `26177`.

For the second pair, use

\[
\frac{149}{100}<d<\frac32,
\qquad 1<b<\frac{201}{200}.
\]

All four follow by squaring. Consequently

\[
\frac{37}{18}<L_j<\frac{700}{447}+\frac{201}{400}
                    <\frac{207}{100}.
\]

The last comparison reduces to `280000<280269`. It gives the asserted
deficit bounds. Finally
`s_j>200/1809>11/100`, since `20000>19899`.

## 3. Exact upper bounds on the remaining star capacities

For one star, its two coefficients must satisfy

\[
\lambda\ge\delta,\qquad \mu\ge0,
\qquad \lambda^2+\mu^2+2s\lambda\mu\le1.
\tag{2}
\]

Here `lambda` supplies the core index and `mu` supplies the pivot.
Let `M(delta,s)` be the largest possible pivot coefficient.

### The distinguished star

For `s=-11/21`, its feasible interval in `lambda` ends at
`21/(8sqrt(5))`. Bound (1) implies

\[
\delta_i<\frac76<\frac{21}{8\sqrt5},
\]

where the second comparison squares to `3920<3969`.
Thus this star is feasible. The unconstrained maximum of `mu` occurs at
`lambda=11/(8sqrt(5))<1<delta_i`. Therefore the largest pivot coefficient
subject to `lambda>=delta_i` occurs at `lambda=delta_i`, on the upper
quadratic root

\[
M_i=\frac{11\delta_i}{21}
       +\sqrt{1-\frac{320\delta_i^2}{441}}.
\]

Set `m=39/50`. The quadratic at this proposed pivot coefficient is
strictly increasing in `lambda` for `lambda>=37/32`. Direct rational
arithmetic gives

\[
\left(\frac{37}{32}\right)^2+
\left(\frac{39}{50}\right)^2
-\frac{22}{21}\frac{37}{32}\frac{39}{50}
=1+\frac{2207}{4480000}>1.
\]

Moreover

\[
m-\frac{11\delta_i}{21}
>\frac{39}{50}-\frac{11}{18}=\frac{38}{225}>0.
\]

Thus `m` lies above the vertex of the quadratic in `mu`, and the
quadratic already exceeds one there. It lies above the upper feasible
root. Consequently

\[
\boxed{M_i<\frac{39}{50}.}\tag{3}
\]

### The two equal stars

They are feasible because `delta_j<4/9<1`, so `(lambda,mu)=(delta_j,0)`
satisfies (2). Since both their inner products and coefficients are
nonnegative, (1) shows that any `lambda>=delta_j` and `mu>=43/50` would
satisfy

\[
\lambda^2+\mu^2+2s_j\lambda\mu
>\left(\frac{43}{100}\right)^2+
\left(\frac{43}{50}\right)^2+
2\frac{11}{100}\frac{43}{100}\frac{43}{50}
=1+\frac{183}{31250}>1.
\]

Therefore

\[
\boxed{M_j=M_k<\frac{43}{50}.}\tag{4}
\]

## 4. Conclusion and scope

Adding (3)--(4) proves the exact strict failure

\[
\boxed{M_i+M_j+M_k<\frac{39+43+43}{50}=\frac52.}
\]

Thus no choice of the three star certificates can repair this fixed
all-swapped core to give coefficient `5/2` at every index, even though
the pivot is uniquely smallest and the normals form a full-dimensional
positive basis. All three individual star deficits remain feasible;
the obstruction is their combined available pivot load.

For orientation only, their sum is approximately `2.4802286`; this
decimal is not used above. The proof refutes the proposed fixed-core
lemma, not the original inequality. A valid global certificate may have
to vary the three core allocations as well as the star allocations.

## 5. Changing the core repairs this example analytically

The same normal configuration has an elementary certificate stronger than
`5/2`; thus its failed fixed-core allocation is demonstrably unrelated to
a counterexample of the geometric inequality.

For the two distinguished core pairs,

\[
u_i\cdot u_j=u_i\cdot u_k=-\frac{19}{21b}
<-\frac9{10}.
\]

Indeed `b<201/200` and `38000>37989`. On each core pair use the
bisector certificate with both coefficients

\[
\frac1{\|u_r+u_s\|}=\frac1{\sqrt{2+2u_r\cdot u_s}}.
\]

The coefficient on each of `ij,ik` is greater than `sqrt(5)`, while
the coefficient on `jk` is at least `1/2` by the triangle inequality.
The three resulting core loads are therefore greater than
`2sqrt(5)`, `sqrt(5)+1/2`, and `sqrt(5)+1/2`, respectively.

On each star pair choose `(lambda,mu)=(0,1)`. This supplies no additional
core load and total pivot load three. Since
`3>sqrt(5)+1/2`, summing these six genuine pair certificates proves

\[
\boxed{Q>\left(\sqrt5+\frac12\right)H>\frac52H
\qquad(H>0)}
\]

for this exact full-dimensional configuration and **every** nonnegative
height vector of positive sum. This repair does not assert that the
bisector core works for every other configuration.

## 6. Even the union of five simple pair witnesses can fall short

There is a second exact obstruction to replacing the full pair distance
by the maximum of the two endpoint witnesses, the bisector witness, and
both original and swapped balancing witnesses. It does not restrict how
these five witnesses are selected from pair to pair.

Take

\[
Y_0=(-1/4,0,7),\quad Y_1=(9,7,-5),\quad
Y_2=(-35/4,-7,-3),\quad Y_3=(0,0,1),
\]

with heights `(h_0,h_1,h_2,h_3)=(7,1,2,7)`. These vectors sum to zero
and span three dimensions. Their lengths are

\[
(a_0,a_1,a_2,a_3)=
(\sqrt{785}/4,\sqrt{155},\sqrt{2153}/4,1),
\]

so the fourth weight is again uniquely smallest. Put `u_i=Y_i/a_i`.
For each pair define the combined witness value

\[
B_{ij}=\max\left\{h_i,h_j,
\frac{h_i+h_j}{\|u_i+u_j\|},
\frac{a_i h_i+a_j h_j}{\|Y_i+Y_j\|},
\frac{a_j h_i+a_i h_j}{\|Y_i+Y_j\|}\right\}.
\]

The following rational upper bounds will prove that their sum is too
small:

| Pair | `U_ij` |
|---|---:|
| 01 | `828/100` |
| 02 | `789/100` |
| 03 | `701/100` |
| 12 | `457/100` |
| 13 | `732/100` |
| 23 | `740/100` |

Here is an exact arithmetic verification of `B_ij<U_ij`. Squaring the
positive endpoints gives the length brackets

\[
7004/1000<a_0<7005/1000,\quad
12449/1000<a_1<12450/1000,\quad
11600/1000<a_2<11601/1000.
\]

Write their lower and upper endpoints as `l_i,r_i`, and set
`l_3=r_3=1`. The three opposite-pair norms and strict lower bounds are

\[
d_{01}=d_{23}=\sqrt{2073}/4>11382/1000,
\]

\[
d_{02}=d_{13}=\sqrt{146}>12083/1000,
\qquad
d_{03}=d_{12}=\sqrt{1025}/4>8003/1000.
\]

Denote these lower bounds by `D_ij`. The six scalar products `Y_i dot Y_j`
in pair order `01,02,03,12,13,23` are

\[
(-149/4,-301/16,7,-451/4,-5,-3).
\]

Let `g_ij` denote the relevant scalar product, and set
`P_ij=l_i l_j` when `g_ij<0`, while `P_03=r_0 r_3`.
Then

\[
\|u_i+u_j\|^2\ge2+2g_{ij}/P_{ij}.
\]

All the following exact rational differences are positive:

| Pair | `U²(2+2g/P)−(h_i+h_j)²` | `U D−(r_i h_i+r_j h_j)` | `U D−(r_j h_i+r_i h_j)` |
|---|---:|---:|---:|
| 01 | `198071472902/13623874375` | `818949/25000` | `2199/25000` |
| 02 | `59616218619/4062320000` | `2309787/100000` | `11787/100000` |
| 03 | `3434201/7005000` | `6603/100000` | `6603/100000` |
| 12 | `141808977/902552500` | `92171/100000` | `7271/100000` |
| 13 | `959122/7780625` | `1724939/25000` | `7439/25000` |
| 23 | `142/725` | `67531/1250` | `5099/5000` |

The first column bounds the bisector witness, the second and third bound
the two balancing witnesses, and both endpoint heights are visibly below
the corresponding `U_ij`. Hence every one of the five witnesses is below
`U_ij`, proving

\[
\boxed{\sum_{i<j}B_{ij}<\frac{4247}{100}
       <\frac{85}{2}=\frac52\sum_i h_i.}
\]

These printed square comparisons and rational identities completely
verify the example. They are not a numerical premise for a universal
claim. The true distances satisfy `q_ij>=B_ij`; the inequality just proved
is an upper bound on the combined **witness values**, not on the true
distance sum. Thus this also rules out a tempting finite-witness proof
route without disproving the geometric conjecture.
