# A hand proof of the sharp closed-face Kazarinoff inequality

**Research proof draft, 12 December 2026.** This document gives a complete
analytic argument. Its proof obligations are explicit inequalities and finite
dimensional geometric arguments printed below. It requires no interval
arithmetic, exhaustive computational search, certificate file, numerical
optimization result, or external program. Software was used during discovery
and to check displayed algebraic identities; those checks are not premises of
the proof. This is not a Lean-verified or independently peer-reviewed result.

## The theorem

Let \(T=\operatorname{conv}(V_1,V_2,V_3,V_4)\) be a nondegenerate Euclidean
tetrahedron, let \(F_i\) be its **closed triangular face** opposite \(V_i\),
and let \(P\in T\), including its boundary. Then
\[
\boxed{\quad
\sum_{i=1}^4\|P-V_i\|
   >2\sqrt2\sum_{i=1}^4\operatorname{dist}(P,F_i).
\quad}                                                       \tag{T}
\]
The constant \(2\sqrt2\) is optimal, even if \(P\) is required to be
strictly interior. In particular the corresponding inequality for distances
to the four supporting planes also holds strictly.

## Structure of the proof

1. A planar deficit lemma supplies a unit-ball dual vector for three side
   planes. Its main ingredient is a three-variable quadratic inequality.
   The quadratic is proved by treating its interior, lower faces, and upper
   faces analytically. One lower-face estimate uses a displayed degree-ten
   polynomial whose positivity follows from concavity and rational endpoint
   bounds; no subdivision or executable checker is used.
2. A minimum enclosing ball selects a face on which that dual vector completes
   a proof of the supporting-plane inequality. The classical circumcenter
   case is rederived explicitly, so the supporting-plane proof is self-contained.
3. A variational argument transfers any universal supporting-plane bound with
   constant at most \(2\sqrt2\) to the closed triangular faces. The new facet
   stationary theorem eliminates the former boundary certificate entirely.

The supporting-plane problem and the sharp limiting configuration are
classical; N. D. Kazarinoff proved the circumcenter case in 1957. Jonathan Clark's
November 2026 manuscript claims a computer-assisted unrestricted supporting-plane
proof. The present draft replaces that computational input by the analytic
argument below and proves the closed-face extension. Historical priority of
the new intermediate lemmas has not been established beyond the literature
audit recorded in this repository.

References:

- N. D. Kazarinoff, *D. K. Kazarinoff's inequality for tetrahedra*, Michigan
  Mathematical Journal 4 (1957), 99–104,
  [DOI 10.1307/mmj/1028988999](https://doi.org/10.1307/mmj/1028988999).
- Jonathan Clark, *Kazarinoff's Tetrahedron Inequality: A Computer-Assisted Proof
  of the 1957 Conjecture on the Erdős–Mordell Inequality in Three Dimensions*,
  version 3, 28 November 2026,
  [DOI 10.5281/zenodo.24635832](https://doi.org/10.5281/zenodo.24635832),
  [author's verifier repository](https://github.com/215philadphia/kazarinoff-verify).

Internal section numbers in each named part are local to that part.


---

## Part I. Fully interior critical points of the deficit quadratic

### A hand proof excluding fully interior critical points

Put \(s=\sqrt2\), \(K=2s\), and let \(\beta_i>0\). Suppose
\[
a_i=K-\frac{\beta_j}{\beta_k}-\frac{\beta_k}{\beta_j}>0,
\qquad A=a_1+a_2+a_3,\qquad \lambda=A/s.
\]
Let \(G\) be the Gram matrix of unit vectors satisfying
\(\sum_i\beta_i v_i=0\), so \(G\beta=0\). Define
\[
F(x)=x^T Gx+\lambda\sum_i x_i(a_i-x_i).
\]

**Proposition.** Every critical point of \(F\) in the box
\(0\le x_i\le a_i\) satisfies
\[
F(x)\le C:=\frac{9250-5825\sqrt2}{1024}<1.
\]
Here \(C\approx0.9884824211\). In particular the desired bound
\(F\le1\) reduces entirely to the boundary of the box; no subdivision
or interval arithmetic is needed to exclude its interior.

#### Proof

The critical equations are
\[
2Gx+\lambda(a-2x)=0.
\]
Taking scalar product with \(\beta\) and then with \(x\) gives
\[
\beta\cdot x=\tfrac12\beta\cdot a,
\qquad F(x)=\tfrac\lambda2 a\cdot x.
\]
Write \(M=\max_i a_i/\beta_i\). Since \(x_i\ge0\),
\[
F(x)\le\frac{A}{4s}M(\beta\cdot a).\tag{1}
\]
It is enough to bound the last expression for each possible maximizing
index. By symmetry take that index to be \(1\), scale \(\beta_1=1\),
and put \(p=\beta_2,q=\beta_3\), \(t=\sqrt{pq}\), and \(u=p+q\).
Then
\[
\begin{aligned}
a_1&=K+2-u^2/t^2,\\
A&=3K+2-u-(u^2+u)/t^2,\\
B:=\beta\cdot a&=K(1+u)+4-2t^2-2u^2/t^2.
\end{aligned}\tag{2}
\]
Each quantity is positive. For fixed \(t\), the first two strictly
decrease as \(u\) increases. The same holds for the third: positivity
of \(a_2,a_3\) gives
\[
s-1<p,q<s+1,
\qquad t<s+1<2s,
\]
whereas \(u\ge2t\), and hence
\[
\frac{\partial B}{\partial u}=K-4u/t^2
\le2s-8/t<0.
\]
Consequently their product is at most its value at \(u=2t\), i.e.
at \(p=q=t\). Write
\[
a_0=2s-2,\qquad d=2s-t-1/t>0.
\]
The bound (1) is therefore at most
\[
\frac{a_0}{4s}(a_0+2d)(a_0+2td)
\le\frac{a_0}{4s}\bigl[a_0+(1+t)d\bigr]^2.\tag{3}
\]
The last inequality is the arithmetic--geometric mean inequality.
Now \((t-s)^2\ge0\) gives \(1/t\ge s-t/2\). Therefore
\[
\begin{aligned}
g(t)&:=a_0+(1+t)d\\
&=4s-3+(2s-1)t-t^2-1/t\\
&\le3s-3+(2s-\tfrac12)t-t^2\\
&\le3s-3+\tfrac14(2s-\tfrac12)^2
 =\tfrac52s-\tfrac{15}{16}.
\end{aligned}
\]
The quantities squared in (3) are positive, so this yields
\[
F(x)\le\frac{2s-2}{4s}
       \left(\frac52s-\frac{15}{16}\right)^2
 =\frac{9250-5825s}{1024}.
\]
Finally \(C<1\) is equivalent to \(5825s>8226\), which follows
by squaring because
\[
2\cdot5825^2-8226^2=194174>0.
\]
This proves the proposition. No Hessian assumption was used. \(\square\)

---

## Part II. Every lower face of the deficit quadratic

### Hand proof for every lower face of the deficit box

Put \(s=\sqrt2\), \(K=2s\). Let positive \(\beta_i\) satisfy the
triangle inequalities, let unit planar vectors satisfy
\(\sum\beta_i v_i=0\), and set
\[
a_i=K-\beta_j/\beta_k-\beta_k/\beta_j>0,\quad
A=\sum_i a_i,\quad \lambda=A/s,
\quad F(x)=\left\|\sum_i x_i v_i\right\|^2
       +\lambda\sum_i x_i(a_i-x_i).
\]

**Theorem.** On every lower face \(x_i=0\), with
\(0\le x_j\le a_j\), one has \(F(x)\le1\). Equality occurs only,
up to permutation and scale, at
\[
\beta=(\sqrt2,1,1),\qquad x=(0,1/\sqrt2,1/\sqrt2).
\]
This proof uses explicit inequalities and one univariate polynomial
whose concavity is proved below. It uses no subdivision, numerical
optimization, or external checker.

#### 1. Parameters and basic bounds

Take the lower face \(x_1=0\). Scaling and interchanging 2 and 3 allow
\[
\beta=(t,e^v,e^{-v}),\quad v\ge0,\quad
q=\cosh v,\quad w=\sinh v.
\]
Write
\[
a_0=2s-2,\quad L=6-3s,
\quad d=K-(t+t^{-1})q,\quad e=(t-t^{-1})w.
\]
Then
\[
a_1=a_0-4w^2,\quad a_2=d-e,\quad a_3=d+e,
\quad c=v_2\cdot v_3=t^2/2-1-2w^2.
\]
All \(a_i\le a_0\), and \(\lambda\le L<2\). Positivity of
\(a_1\) gives
\[
q^2<(s+1)/2<121/100,\qquad 1\le q<11/10.
\]
The positivity of \(d\) also implies
\(s-1<t<s+1\). Define the symmetric comparison quantities
\[
d_0(t)=K-t-t^{-1},\quad
\lambda_0(t)=(a_0+2d_0(t))/s
             =6-s-s(t+t^{-1}),\quad
c_0(t)=t^2/2-1.
\]
They satisfy
\[
a_2+a_3\le2d_0(t),\quad
\lambda\le\lambda_0(t),\quad c\le c_0(t).
\]
In coordinates \(X=x_2,Y=x_3\),
\[
F=(1-\lambda)(X^2+Y^2)+2cXY+\lambda(a_2X+a_3Y).\tag{1}
\]

#### 2. All points with \(t\le1\)

Here \(c\le-1/2\). First increase \(\lambda\) to \(L\), using
\(X(a_2-X)+Y(a_3-Y)\ge0\); then increase each \(a_i\) to \(a_0\).
Equation (1) is at most
\[
(1-L)(X^2+Y^2)-XY+La_0(X+Y).
\]
This strictly concave quadratic has maximum
\[
\frac{L^2a_0^2}{2L-1}
=\frac{3096-2160s}{49}<1.
\]
For the strict inequality it suffices to use \(s>24/17\).

#### 3. A uniform quadratic comparison for \(1\le t\le21/16\)

Put \(a=a_0\), \(b=2d_0(t)-a_0\), \(\ell=\lambda_0(t)\),
\(c_0=c_0(t)\), and \(z=\ell-1\). Throughout this interval,
\(b>0\), \(\ell>3/2\), and \(|c_0|\le1/2\), so
\(D=z^2-c_0^2>0\).

As in Section 2, increase \(\lambda\) to \(\ell\). Since \(X,Y\ge0\),
\(a_2,a_3\le a\), and \(a_2+a_3\le a+b\),
\[
a_2X+a_3Y\le\max\{aX+bY,bX+aY\}.
\]
Increasing \(c\) to \(c_0\) therefore bounds \(F\) by one of two
strictly concave quadratic forms with the same unconstrained maximum
\[
M(t)=\frac{\ell^2\{z(a^2+b^2)+2c_0ab\}}{4(z^2-c_0^2)}.
\tag{2}
\]
We prove \(M(t)<1\) on this entire interval in Section 6 below.

#### 4. Maxima when \(t\ge21/16\)

##### 4.1 There is no maximum with both coordinates free

Use \(X=y-z',Y=y+z'\). Then
\[
F=-2U y^2-2V(z')^2+2\lambda(dy+ez'),\quad
U=\lambda-1-c,\quad V=\lambda-1+c.
\]
At a critical point with both coordinates free,
\(y=\lambda d/(2U)\). Because \(X+Y\le a_2+a_3=2d\), necessarily
\[
\lambda\ge2(1+c).
\]
But a direct substitution gives
\[
\lambda-2(1+c)
=\lambda_0(t)-t^2
 +(q-1)\{(4-2s)(q+1)-s(t+t^{-1})\}.
\]
The expression in braces is negative: \(q+1<21/10\),
\(t+t^{-1}\ge2\), and
\[
(4-2s)\frac{21}{10}-2s=(42-31s)/5<0.
\]
Also \(\lambda_0(t)-t^2\) strictly decreases for \(t\ge1\), and
\(\lambda_0(13/10)-(13/10)^2<0\) (use \(s>24/17\)).
Thus no such maximum exists when \(t\ge21/16>13/10\).

##### 4.2 A maximum with one coordinate at its upper bound

If \(\lambda\le1\), the quadratic is convex in each coordinate
separately and its maximum is at a vertex. Suppose \(\lambda>1\),
\(X=a_2\), and \(Y\) is free. The critical equation gives
\[
Y=\frac{\lambda a_3+2ca_2}{2(\lambda-1)}.
\]
Feasibility \(0\le Y\le a_3\) implies
\[
F=a_2^2+
  \frac{(\lambda a_3+2ca_2)^2}{4(\lambda-1)}
\le a_2^2+(\lambda-1)a_3^2.\tag{3}
\]
Since \(1<\lambda\le\lambda_0<2\), the largest value of the right
side under \(a_2,a_3\le a_0\), \(a_2+a_3\le2d_0\) is at most
\[
\begin{cases}
a_0^2+(\lambda_0-1)(2d_0-a_0)^2,&2d_0\ge a_0,\\
a_0^2,&2d_0<a_0.
\end{cases}
\]
Indeed this follows by maximizing the convex quadratic in \(a_2\)
at an endpoint while keeping their sum fixed; the larger coefficient
is the coefficient of \(a_2^2\).

For \(t\ge1\), both \(\lambda_0(t)\) and \(d_0(t)\) decrease.
Consequently (3) is at most the larger of \(a_0^2\) and
\[
H_*:=a_0^2+(\lambda_0(21/16)-1)
                    (2d_0(21/16)-a_0)^2
 =\frac{1203635}{9408}
  -\frac{851285401s}{9483264}<1.
\]
For an exact check, \(s>1393/985\) gives
\[
H_*<\frac{1317793601}{1334430720}<1.
\]

##### 4.3 Axis edges and vertices

If one coordinate is zero, the remaining expression is
\((1-\lambda)Y^2+\lambda a_3Y\). Its derivative is positive
on \(0\le Y\le a_3\), since \(0<\lambda<2\). Thus an axis edge
is maximized at its nonzero endpoint.

Vertices with one or no nonzero coordinate have value at most
\(a_0^2<1\). The remaining vertex is \((a_2,a_3)\), where the
penalty vanishes and the value is
\(E=\|a_2v_2+a_3v_3\|^2\). The next section proves \(E\le1\),
with the required sharp equality statement.

#### 5. A self-contained pair-vertex inequality

We only need \(t\ge1\), since Section 2 handled \(t\le1\).
Set \(h=q-1\), so \(0\le h<1/10\). Direct expansion gives
\[
E_0-E=\frac{4h}{t}(Q_0+Q_1h+Q_2h^2+4th^3),\tag{4}
\]
where
\[
E_0=[2st-t^2-1]^2=[1-(t-s)^2]^2,
\]
and
\[
\begin{aligned}
Q_0&=st^4-2t^3-7st^2+24t-8s,\\
Q_1&=-t^3-12st^2+28t-12s,\\
Q_2&=-4(st^2-4t+s).
\end{aligned}
\]
Here \(Q_1<0\) for \(t\ge1\): it is negative at 1 and has negative
first derivative there and a decreasing first derivative afterward.
Also \(Q_2>0\) because \(s-1<t<s+1\). Thus the bracket in (4)
is bounded below by \(R(t)=Q_0+Q_1/10\).

To prove \(R>0\), set \(u=t-2\ge-1\). Then
\[
R(t)=u^2\{su^2+(8s-21/10)u+(79s-63)/5\}+Bu+C,
\]
where
\[
B=(8-4s)/5,\quad C=184/5-26s.
\]
The expression in braces is increasing for \(u\ge-1\), hence at
least \(J=44s/5-21/2>0\). Therefore
\[
R(t)\ge Ju^2+Bu+C>0.
\]
The last strict inequality follows from
\[
4JC-B^2=(59748s-84496)/25>0,
\]
whose numerator is positive because
\(2\cdot59748^2-84496^2=72992>0\).

We have proved \(E\le E_0\), strictly if \(q>1\). Since \(d_0>0\),
\(2st-t^2-1=td_0\) lies in \((0,1]\). Hence \(E_0\le1\),
with equality precisely when \(t=s\). Equation (4) then forces
\(q=1\). Thus the only sharp pair vertex is the stated one.

#### 6. The univariate comparison is a concavity calculation

Define the polynomial
\[
P(t)=t^5\bigl[4(z^2-c_0^2)
 -\ell^2\{z(a^2+b^2)+2c_0ab\}\bigr],\tag{5}
\]
using Section 3's explicit quantities. Clearing denominators makes
this a polynomial of degree 10. Because \(D>0\), the desired
\(M(t)<1\) is equivalent to \(P(t)>0\).

Here is a short exact certificate for that positivity on
\([1,21/16]\). The elementary rational bounds
\[
\frac{1393}{985}<s<\frac{577}{408}
\]
follow from \(2\cdot985^2-1393^2=1\) and
\(577^2-2\cdot408^2=1\).

Write \(r=t-1\in[0,5/16]\). In the expansion
\(P''(1+r)=\sum_{j=0}^8(\alpha_j+\gamma_js)r^j\), all
\(\gamma_j\) are positive. Replacing \(s\) by \(577/408\)
gives the following coefficientwise upper bound:
\[
\begin{aligned}
408P''(1+r)<{}&-896-384r-29088r^2-438400r^3\\
&-570960r^4+507696r^5-321664r^6\\
&-1201536r^7+537120r^8.
\end{aligned}\tag{6}
\]
For completeness, the coefficients \(\gamma_j\), in increasing
order, are
\[
(344704,1345152,2261664,2173760,1329840,
531888,131264,16704,1440).
\]
Thus (6) is checked simply by expanding (5). Since \(r\le5/16\),
the paired terms satisfy
\[
-570960r^4+507696r^5\le-412305r^4,
\]
\[
-1201536r^7+537120r^8\le-1033686r^7.
\]
All remaining coefficients in (6) are negative. Therefore \(P''<0\)
on the whole interval: \(P\) is strictly concave, and its minimum
is at an endpoint.

Finally,
\[
P(1)=15000s-21213>195/985>0,
\]
and direct substitution in (5) gives
\[
P(21/16)=
\frac{-12598360981597251+8908388991369730s}{137438953472}
>\frac{59620948331}{27075473833984}>0,
\]
where the last bound uses \(s>1393/985\). This proves \(P>0\),
then \(M<1\), and completes all lower-face cases. \(\square\)

---

## Part III. Every one-upper maximum of the deficit quadratic

### A strict hand bound for every one-upper-coordinate maximum

Use the deficit-box notation from the preceding lemmas: \(s=\sqrt2\),
\(K=2s\), \(a_i=K-\beta_j/\beta_k-\beta_k/\beta_j>0\),
\(\lambda=(a_1+a_2+a_3)/s\), and
\[
F(x)=x^TGx+\lambda\sum_i x_i(a_i-x_i),\qquad G\beta=0.
\]
Suppose a box maximum has exactly one upper coordinate \(x_i=a_i\),
and both other coordinates are strictly between zero and their upper bounds.
We prove \(F<1\), without any ordering assumption on \(\beta_i\).

If \(\lambda\le1\), separate convexity reduces the global maximum to box
vertices, which are covered separately. Assume \(\lambda>1\) and put
\(z=\lambda-1>0\). Write \(j,k\) for the two free indices and
\(c=G_{jk}\). The free-coordinate Hessian at a local maximum makes
\[
B=\begin{pmatrix}z&-c\\-c&z\end{pmatrix}
\]
positive semidefinite. The free critical equations give the exact identity
\[
F(x)=a_i^2+(x_j,x_k)B(x_j,x_k)^T.                 \tag{1}
\]
This identity and the argument below also allow singular \(B\).

At a box maximum, the gradient is zero in the free coordinates and
nonnegative at the upper coordinate. Taking its scalar product with
\(\beta>0\), and using \(G\beta=0\), gives
\[
\beta_jx_j+\beta_kx_k\le D/2,
\qquad D=\beta_ja_j+\beta_ka_k-\beta_i a_i>0.       \tag{2}
\]
The quadratic form in (1) is convex. Its maximum on the positive triangle
defined by (2) is at a vertex. Consequently
\[
F(x)\le a_i^2+
       \frac{zD^2}{4\min(\beta_j,\beta_k)^2}.      \tag{3}
\]

Normalize \(\beta_j=b\ge1\), \(\beta_k=1\), and \(\beta_i=r>0\).
Then \(1\le b<1+s\), and
\[
\begin{aligned}
a_i&=a(b):=2s-b-b^{-1},\\
D&=2s(b+1-r)-2b/r
   \le d(b):=2s(b+1)-4\sqrt{sb},\\
z&\le Z(b):=5-
   \frac{b+b^{-1}+2\sqrt b+2/\sqrt b}{s}.
\end{aligned}                                                    \tag{4}
The second line is AM--GM applied to \(2sr+2b/r\). The last line is
AM--GM applied to
\((1+1/b)r+(b+1)/r\) in the expression for \(\lambda\).
For \(b\ge1\), \(a\) and \(Z\) decrease, while \(d\) increases and
is positive. If the right side \(Z\) is nonpositive, a maximum under
consideration is impossible because \(z>0\).

Three elementary ranges finish (3):

| Range of \(b\) | Upper bounds for \(a(b)^2,Z(b),d(b)\) | Bound for \(F\) |
|---|---|---|
| \([1,3/2]\) | \(7/10,\ 19/25,\ 5/4\) | \(319/320<1\) |
| \([3/2,2]\) | \(4/9,\ 3/5,\ 9/5\) | \(4187/4500<1\) |
| \([2,1+s)\) | \(1/9,\ 1/4,\ 5/2\) | \(289/576<1\) |

Here are exact checks for the caps, to keep the proof independent of decimal
evaluation. The elementary bounds \(140/99<s<99/70\) follow by squaring.
They imply
\[
(2s-2)^2<7/10,\quad 5-3s<19/25,\quad
a(3/2)<2/3,\quad a(2)<1/3,\quad Z(2)<1/4.
\]
For the first height cap,
\(d(3/2)=5s-4\sqrt{3s/2}<5/4\): squaring the positive quantities
reduces it to \(584s>825\), and
\(2\cdot584^2-825^2=1487>0\).
For the second,
\(d(2)=6s-4\sqrt{2s}<9/5\) reduces in the same way to
\(1340s>1881\), which follows from \(s>140/99\).
Also
\[
Z(3/2)=5-13s/12-5\sqrt3/3<175/297<3/5,
\]
using \(s>140/99\) and \(\sqrt3>19/11\).
Finally,
\[
d(1+s)=4(1+s-\sqrt{2+s})<86/35<5/2,
\]
because \(s<99/70\) and \(\sqrt{2+s}>9/5\).
Every displayed cap is thus an elementary rational or squared comparison.
This proves the strict one-upper bound. \(\square\)

---

## Part IV. Every two-upper maximum of the deficit quadratic

### Every box maximum with two upper coordinates has a strict gap

Use the deficit-box notation K=2s, s=sqrt(2), a_i=K-beta_j/beta_k-beta_k/beta_j>0, A=sum a_i, lambda=A/s, and

    F(x)=x^T Gx+lambda sum_i x_i(a_i-x_i), G beta=0.

Put a0=K-2 and L=3a0/s=6-3s. Then a_i<=a0 and lambda<=L.

This proof uses the already proved lower-face pair-vertex comparison: if beta=(t,e^v,e^(-v)), v>=0, t>=1, then

    ||a_2 v_2+a_3 v_3||^2 <= E0(t):=[1-(t-s)^2]^2.     (P)

See Part II, Section 5, for its complete hand proof.

Suppose x is a local maximum of F on its box, exactly two coordinates equal their upper endpoints, and the remaining coordinate is strictly positive and free. If lambda<=1, separate convexity reduces the global bound to the already proved box vertices, so assume lambda>1. Let g=grad F. Then g is zero at the free coordinate and nonnegative at both upper coordinates. The kernel identity gives

    0<=beta dot g=lambda(beta dot a-2 beta dot x).

Thus, if k is free,

    beta_k a_k>sum_{i!=k} beta_i a_i.                   (1)

#### 1. Only the largest relation coefficient can be free

Sort beta=(r,b,1), r>=b>=1. The middle coefficient cannot satisfy (1), since its dominance difference is

    b a_2-r a_1-a_3=K(b-r-1)+2r/b.

For fixed b this decreases with r>=b (its derivative is -K+2/b<0) and is at most 2-K<0.

If the smallest coefficient satisfied (1), put p=r+b>=2 and q=rb. The condition would give

    2q>K(p-1), q<=p^2/4,

and hence p^2-4s(p-1)>0. This convex quadratic is negative at 2 and at 13/3; at the latter endpoint use 169<120s, which follows by squaring. It is therefore negative throughout [2,13/3], so p>13/3. But direct substitution yields

    A=3K+2-p-p(p+1)/q
      <=3K-2-p-4/p
      <6s-283/39<s,

because p+4/p increases for p>=2 and 5s<283/39 (square both positive quantities). This contradicts lambda>1.

Therefore the largest beta is the free coordinate.

#### 2. A one-variable strict bound

Rescale to beta=(t,e^v,e^(-v)) with v>=0 and t>=e^v>=1, and let q=cosh(v)>=1. Write x_2=a_2, x_3=a_3 and 0<x_1<a_1. The kernel identity yields

    0<2t x_1<=D:=t a_1-e^v a_2-e^(-v)a_3
                   =K(t-2q)+2/t.                      (2)

In particular t^2-2t+1/s>0. Since t>=1 and s>4/3, its upper root exceeds 3/2. Hence t>3/2.

Also put d0(t)=K-t-1/t. We have a_1<=a0 and a_2+a_3<=2d0(t). Since lambda>1,

    a0+2d0(t)>s,
    t+1/t<(5s-2)/2<71/28<541/210=21/10+10/21,

where s<99/70 was used. As t+1/t increases for t>=1, this proves t<21/10.

From (2),

    0<x_1<=h(t):=s-2s/t+1/t^2.

The function h increases for t>=3/2, because h'(t)=2(st-1)/t^3>0. The free-coordinate critical equation gives the exact value identity

    F(x)=||a_2 v_2+a_3 v_3||^2+(lambda-1)x_1^2.

By (P),

    F(x)<=E0(t)+(5-3s)h(t)^2.                          (3)

On the present interval t>s and t<s+1, E0(t) decreases.

If 3/2<t<=8/5, equation (3) is at most

    E0(3/2)+(5-3s)h(8/5)^2
      <=(139/140)^2+(4/5)(13/320)^2
      =6191001/6272000<1.

Here 7/5<s<99/70 gives E0(3/2)=(3s-13/4)^2<=(139/140)^2, 5-3s<=4/5, and h(8/5)=25/64-s/4<=13/320.

If 8/5<=t<21/10, equation (3) is at most

    E0(8/5)+(5-3s)h(21/10)^2
      <=(169/175)^2+(25/33)(1297/4410)^2
      =16014717013/16044682500<1.

Here 140/99<s<99/70 gives E0(8/5)=(16s/5-89/25)^2<=(169/175)^2, 5-3s<=25/33, and h(21/10)=s/21+100/441<=1297/4410. The rational bounds follow by squaring: 140^2<2*99^2 and 99^2>2*70^2.

All two-upper maxima with no zero coordinate are therefore strictly below 1. The proof is analytic and involves only the already proved pair comparison and the displayed rational inequalities.

---

## Part V. The complete deficit norm theorem

### From the quadratic box theorem to the full deficit norm lemma

Put \(s=\sqrt2\) and \(K=2s\). Let \(v_1,v_2,v_3\) be noncollinear
planar unit vectors with a strictly positive relation
\(\sum_i\beta_i v_i=0\). Define
\[
T_i=\beta_j/\beta_k+\beta_k/\beta_j,\qquad
\delta_i=(K-T_i/s_i)_+,
\]
where \(0<s_i\le1\) and \(\{i,j,k\}=\{1,2,3\}\). For arbitrary signs
\(\epsilon_i\in\{-1,1\}\), set
\[
u_i=(s_i v_i,\epsilon_i\sqrt{1-s_i^2}).
\]

**Deficit norm theorem.**
\[
\boxed{\left\|\sum_i\delta_i u_i\right\|\le1.}       \tag{D}
\]
Equality requires, after permutation and scaling,
\[
\beta=(\sqrt2,1,1),\qquad
\delta_1=0,\quad s_2=s_3=1,\quad
\delta_2=\delta_3=1/\sqrt2.
\tag{E}
\]
Conversely these conditions give equality. Thus equality has exactly two
active deficits and both active vectors are horizontal; with three positive
deficits the inequality is strict.

#### 1. The complete quadratic box theorem

Suppose first that all \(a_i:=K-T_i\) are positive. Let \(G\) be the
Gram matrix of the planar vectors and put
\[
A=\sum_i a_i,\qquad \lambda=A/s,\qquad
F(x)=x^TGx+\lambda\sum_i x_i(a_i-x_i),
\qquad 0\le x_i\le a_i.
\]
The preceding four analytic estimates prove
\[
F(x)\le1.                                             \tag{B}
\]
Here is the exhaustion of the cases, including all boundary possibilities.
A maximum exists on the compact box. If a coordinate is zero, the lower-face
theorem applies. At the all-upper corner \(x=a\), the value is
\(\|W\|^2\), where \(W=\sum_i a_i v_i\); it is strictly less than the
largest pair-vertex value. Indeed, if it were at least every pair value,
\(\|W\|^2\ge\|W-a_i v_i\|^2\) would give
\(W\cdot v_i\ge a_i/2>0\) for each index, contradicting
\(\sum_i\beta_i v_i=0\). Every pair value is at most 1 by the lower-face
theorem.

If \(\lambda\le1\), \(F\) is convex in each coordinate separately, so
a box vertex attains its maximum. The preceding observations cover every
vertex. The only sharp lower vertex has \(\lambda=3-\sqrt2>1\), so the
case \(\lambda\le1\) is strict throughout the box. If \(\lambda>1\), a
remaining maximum with no zero coordinate has
zero, one, or two upper coordinates. These are exactly the interior critical,
one-upper, and two-upper cases proved above, each with a strict bound below 1.

Consequently equality in (B) occurs only on a lower face and its complete
classification there is
\[
\beta=(s,1,1),\qquad x=(0,1/s,1/s),
\tag{B-eq}
\]
up to scaling and permutation. This proves the full box theorem.

#### 2. An exact ellipse bound

For an active deficit let \(a=K-T>0\) and put
\(x=\delta s_i=Ks_i-T\), \(y=\delta\sqrt{1-s_i^2}\). Then
\(0<x\le a\), and direct substitution gives
\[
y^2=\frac{x^2(a-x)(K+T+x)}{(T+x)^2}
\le\frac{2a}{K}x(a-x).                                \tag{1}
\]
The inequality follows from the explicit factorization
\[
2a(T+x)^2-Kx(K+T+x)
=(a-x)\{(K-2a)x+2T^2\}\ge0.
\]
Here \(T\ge2\), so \(a\le K-2<K/2\). For \(0<x<a\), (1) is
strict. An inactive deficit has \(x=y=0\) and satisfies (1) directly.

Writing \(a_i=(K-T_i)_+\), \(A_+=\sum_i a_i\), and using Cauchy's
inequality on the nonzero \(a_i\), we obtain
\[
\left(\sum_i y_i\right)^2
\le\frac{A_+}{s}\sum_i x_i(a_i-x_i).                  \tag{2}
\]
Changing vertical signs can only reduce the norm. Thus
\[
\left\|\sum_i\delta_i u_i\right\|^2
\le\left\|\sum_i x_i v_i\right\|^2
   +\frac{A_+}{s}\sum_i x_i(a_i-x_i).                 \tag{3}
\]
When every untruncated \(K-T_i\) is positive, (B) applies to (3), even
if some actual deficits \(\delta_i\) vanish.

#### 3. When an untruncated coefficient is nonpositive

This case has its own short strict bound and needs no two-vector lifting
lemma. Scale and order the relation coefficients as
\(\beta=(r,b,1)\), \(1\le b\le r\). The smallest untruncated
coefficient is \(K-r-r^{-1}\), at index 2. If it is nonpositive,
\(r\ge1+s\). Only indices 1 and 3 can have positive coefficients, and
\[
v_1\cdot v_3=(b^2-r^2-1)/(2r)<0.
\]
With no positive coefficient the vector is zero. With only one positive coefficient, (D) follows strictly from
\(\delta_i\le K-2<1\). If both are positive, their sum satisfies
\[
\begin{aligned}
A_+&=2K-(1+1/r)b-(1+r)/b\\
&\le2K-2(\sqrt r+1/\sqrt r)\\
&\le4s-2\sqrt{2+2s}<4/3<s.
\end{aligned}                                                    \tag{4}
The first comparison is AM--GM; the second uses that
\(\sqrt r+1/\sqrt r\) increases for \(r\ge1\). For the last strict
comparison, squaring reduces it to \(42s>58\).

Each positive coefficient is at most \(K-2<5/6\). For two nonnegative
numbers at most \(5/6\) with sum at most \(4/3\), convexity gives
\[
a_1^2+a_3^2\le(5/6)^2+(1/2)^2=17/18<1.
\]
The quadratic in (3) is separately convex because \(A_+/s<1\).
Its maximum is at a vertex of its two-dimensional box. Every such vertex
has squared planar norm at most \(17/18\), since the pair inner product
is negative. This proves (D) strictly in this case.

#### 4. Equality and strictness

Equality in (D) is impossible in Section 3. In the positive-coefficient
case it requires equality in the box theorem, hence (B-eq). For an active
index, \(x_i=a_i\) means \(Ks_i-T_i=K-T_i\), so \(s_i=1\).
The two active vectors therefore have zero vertical component; their
planar directions are orthogonal in (B-eq), and their coefficients are
\(1/s\). This proves exactly (E), including its converse.
All steps are explicit algebra, convexity, or Cauchy's inequality. \(\square\)

---

## Part VI. The unrestricted supporting-plane theorem

### A constructive analytic proof of the supporting-plane inequality

Research proof draft, 2026-12-12. The deficit norm theorem proved above supplies the only geometric inequality used in the dual-vector construction. All cases of the minimum enclosing ball, including the classical circumcenter case, are proved below by explicit analytic arguments.

Put K=2sqrt(2). Let H_i be the altitude from V_i to the supporting plane of its opposite facet. For P in the tetrahedron, let h_i(P) be the distance to that supporting plane; it is affine on the tetrahedron and equals lambda_i(P) H_i.

#### 1. The proved norm lemma

Let w_1,w_2,w_3 be planar unit vectors with a positive relation

    beta_1 w_1 + beta_2 w_2 + beta_3 w_3 = 0.

Set T_i=beta_j/beta_k+beta_k/beta_j, with {i,j,k}={1,2,3}. Given 0<s_i<=1 and arbitrary signs epsilon_i in {-1,1}, put

    n_i=(s_i w_i, epsilon_i sqrt(1-s_i^2)),
    delta_i=(K-T_i/s_i)_+.

The deficit norm theorem gives

    ||sum_i delta_i n_i|| <= 1.                         (L)

It is enough to prove this when every epsilon_i=+1: the horizontal sum is unchanged and the absolute value of the vertical sum can only decrease when signs are changed. Thus the signed version follows immediately from the proved deficit norm theorem. Zero vertical components cause no problem.

#### 2. An affine triangle identity, including obtuse triangles

Let A_1,A_2,A_3 be a nondegenerate triangle in a plane E, with planar circumcenter Q and circumradius rho. No assumption is made that Q belongs to the triangle. Write e_i=|A_j-A_k| for its side lengths, ell_i for its altitudes, and let d_i(X) be the signed distance in E to side j k, positive towards A_i. Let w_i be the outward unit normal to side j k, so d_i(X)=b_i-w_i dot X in planar coordinates. Then

    sum_i e_i w_i=0,
    T_i=e_j/e_k+e_k/e_j.

Define three fixed unit vectors u_j=(Q-A_j)/rho. For every X in E,

    B(X):=sum_j (X-A_j) dot u_j = sum_i T_i d_i(X).      (1)

Proof: both sides are affine in X. At X=A_i, the left side is

    sum_{j!=i} |A_i-A_j|^2/(2rho)
      = (e_j^2+e_k^2)/(2rho).

The right side is T_i ell_i. The identity ell_i=e_j e_k/(2rho), obtained from the area and circumradius formulas, makes these equal. Equality at the three affinely independent vertices proves (1) on E. This also proves explicitly that obtuse bases are allowed.

For comparison, the usual swapped-normal vector

    z_j=(e_k w_i+e_i w_k)/e_j

is unit because swapping the coefficients in a two-vector sum preserves its squared norm, and e_i w_i+e_k w_k=-e_j w_j. Its resulting weighted triangle inequality is the same affine identity (1); the vertex-value argument above avoids having to identify each z_j individually with a radial circle vector.

#### 3. One-vector repair from the norm lemma

Take a tetrahedron with base A_1 A_2 A_3 in E and apex D outside E. For i=1,2,3 choose the unit normal n_i to the side facet opposite A_i so that

    h_i(X)=n_i dot (D-X)  for X in the base triangle.

The horizontal component of n_i is s_i w_i, with 0<s_i<=1. Consequently h_i(X)=s_i d_i(X) on E. Its vertical component may have either sign, which is allowed by (L).

Use (L) to define w=sum_i delta_i n_i with ||w||<=1, and put u_D=-w. For X in the base triangle,

    B(X)+(X-D) dot u_D
      =sum_i (T_i/s_i+delta_i) h_i(X)
      >=K sum_i h_i(X).                                (2)

The fourth facet distance vanishes on the base. Thus these four unit-ball vectors certify all three base-vertex margins.

At the apex, its own vector makes no contribution. Its remaining margin is

    M_D=sum_{j=1}^3 (D-A_j) dot (Q-A_j)/rho - K H_D.     (3)

If M_D>=0, (2) and (3) prove the whole tetrahedron inequality. Indeed the function

    L(P)=sum_{V in {A_1,A_2,A_3,D}} (P-V) dot u_V
             -K sum_i h_i(P)

is affine in P and nonnegative at all four vertices, hence nonnegative everywhere in their convex hull. Cauchy's inequality then gives

    sum_V |P-V| >= sum_V (P-V) dot u_V >=K sum_i h_i(P).

Thus a single good apex margin suffices. The lemma supplies the repair vector explicitly, not through a convex optimizer.

#### 4. Minimum-enclosing-ball face selection

Every nondegenerate tetrahedron has a minimum enclosing ball. Choose a minimal set of its boundary vertices whose convex hull contains the ball center. Such a set has size 2,3, or 4: the center lies in the convex hull of the active vertices by the usual separating-direction argument, and minimality gives relative interior membership. Similarity normalizes its radius to 1 and center to zero.

##### 4.1 Four supporting vertices

The minimum ball is the tetrahedron's circumsphere and its circumcenter is interior. This is N. D. Kazarinoff's 1957 case. Here is a self-contained derivation, so no external mathematical proof is needed.

First note the following planar fact. If three distinct points W_1,W_2,W_3 on a circle of radius R centered at zero enclose a point -t e with t>0 and |e|=1, then e dot sum W_i<R. Indeed, the ray in direction -e is in the positive cone of at most two of the W_i. After division by R, write alpha u+beta v=-c e with alpha,beta>=0, c>0 and |u|=|v|=1. A missing second generator can be assigned coefficient zero. Then

    e dot (u+v)=-(alpha+beta)(1+u dot v)/c<=0.

The third point contributes at most 1. Equality would force v=-u, with the pair parallel to e, and the third point equal to e, duplicating a vertex. Thus the bound is strict. The existence of two generators is the elementary planar cone fact (equivalently conic Caratheodory in dimension two).

For any vertex A, orient coordinates so its opposite face is z=h, and write A=(v,-a), B_j=(w_j,h), j=1,2,3. Since the origin is strictly interior, a,h>0. Unit circumradius gives |v|=sqrt(1-a^2) and |w_j|=sqrt(1-h^2). The ray from A through zero meets the opposite face at horizontal coordinate -(h/a)v. If v!=0, the planar fact therefore gives

    v dot sum_j w_j <sqrt((1-a^2)(1-h^2)).

Consequently

    sum_j |A-B_j|^2
      >6+6ah-2sqrt((1-a^2)(1-h^2)).

Put u=(a+h)/(1+ah), which belongs to [0,1]. The identity

    sqrt((1-a^2)(1-h^2))=(1+ah)sqrt(1-u^2)

and Cauchy's inequality K u+sqrt(1-u^2)<=sqrt(K^2+1)=3 show that the last expression is at least 2K(a+h). If v=0, then a=1 and the coefficient below is exactly 3>K instead. Thus, writing H_A=a+h,

    b_A:=sum_j |A-B_j|^2/(2H_A)>K

for every vertex.

Finally the fixed circle vectors u_i=-V_i give

    R(P)>=sum_i(P-V_i) dot(-V_i)=B(P).

Both B(P) and sum_i b_i h_i(P) are affine on the tetrahedron and agree at each vertex, since B(V_i)=sum_{j!=i}|V_i-V_j|^2/2=b_i H_i. Therefore

    R(P)>=sum_i b_i h_i(P)>K sum_i h_i(P).

At least one h_i(P) is positive at every point of a nondegenerate tetrahedron. This proves the four-support case with no computational input.

##### 4.2 Three supporting vertices

Let A_1,A_2,A_3 be the supporting base, and D the remaining vertex. Their planar circumcenter is zero, their circumradius is 1, and zero lies inside the base. Put S=A_1+A_2+A_3. Then

    |S|<=1.                                            (4)

For an elementary proof, apply the planar projection fact from Section 4.1 in every unit direction e: since zero is strictly inside the supporting base, a small point -t e also belongs to it. Thus e dot S<1 for every e, and in particular |S|<1 by choosing e parallel to S (the case S=0 is immediate). This proves (4) with a strict gap for minimal three-point support.

Write D=d+z nu, where d is horizontal, nu is a unit normal, and z=H_D>0 after orientation. Since |D|<=1,

    d dot S+Kz <=sqrt(|S|^2+K^2) sqrt(|d|^2+z^2)<=3.

The apex margin (3) is 3-d dot S-Kz, so it is nonnegative (strict for a minimal three-point support).

##### 4.3 Two supporting vertices: the new selection inequality

Write the two supporting vertices as A=(-1,0,0), B=(1,0,0). After an orthogonal change of coordinates, the remaining vertices are

    C=(c,p,0), D=(d,q cos(phi),q sin(phi)),

with p,q>0, 0<phi<pi, and c^2+p^2<=1, d^2+q^2<=1. Nondegeneracy ensures p,q and sin(phi) are nonzero. Put

    t=(1-c^2-p^2)/(2p)>=0,
    u=(1-d^2-q^2)/(2q)>=0.

Interchange C and D if needed so that t<=u. Then the circumcenter and radius of base ABC are

    Q=(0,-t,0), rho=sqrt(1+t^2).

The apex margin (3), multiplied by rho, is

    N-K rho q sin(phi),
    N=3-pt-cd-(p+3t)q cos(phi).                         (5)

This follows by substituting Q, A, B, C in (3). Notice that Q can be outside the base; Section 2 explicitly allowed that.

Since u>=t,

    d^2+q^2+2tq<=1,
    d^2+(q+t)^2<=rho^2.                                (6)

Set

    B0=sqrt((p+3t)^2+8rho^2), A0=3-pt.

Two applications of Cauchy's inequality give

    cd+q[(p+3t)cos(phi)+K rho sin(phi)]
      <=cd+B0 q
      <=rho sqrt(c^2+B0^2)-B0 t.                       (7)

It remains to show

    rho sqrt(c^2+B0^2)<=A0+B0 t.                        (8)

If t=0, c^2+p^2=1 and c^2+B0^2=9, so (8) is equality. Suppose t>0. We have

    c^2=1-p^2-2pt,
    B0^2=p^2+6pt+17t^2+8,
    A0>=5/2,

because 0<=pt<=1/2. Direct expansion of the squared difference in (8) gives

    (A0+B0 t)^2-rho^2(c^2+B0^2)
      =2t[A0 B0-(5p+9t-p^2t-pt^2)].                    (9)

Its bracket is strictly positive. In fact

    4(5p+9t)^2-25 B0^2
      =75p^2+210pt-101t^2-200
      <=75+60pt-101t^2-200
      <=-95-101t^2<0,                                  (10)

where p^2+2pt<=1 and pt<=1/2 were used. Hence

    5p+9t < (5/2)B0 <=A0 B0.

Dropping the nonnegative terms p^2t and pt^2 makes the bracket in (9) only smaller, so (9) is positive. Both sides of (8) are nonnegative, proving (8), strictly when t>0. Equations (5)-(8) yield M_D>=0.

This completes the face selection for every tetrahedron with a two-point minimum-ball support.

#### 5. Unrestricted strict conclusion

Since (L) is now proved analytically, every nondegenerate tetrahedron satisfies the supporting-plane Kazarinoff inequality for every point in it. The four-support case has a self-contained proof in Section 4.1; Sections 2-4 cover two- and three-point support. No result from an interval verifier is used.

The proof above establishes the nonstrict inequality. For strictness, equality in the three fixed base Cauchy bounds forces P=Q, since the three base vertices are noncollinear. For two-point support with t>0, Q is outside the base, hence outside the tetrahedron, so equality is impossible. In every other repair case Q belongs to the base plane and the apex has nonzero height. The equality classification in the proved deficit norm theorem says that the repair norm is strictly less than one with three active deficits, whereas a unit-norm equality with at most two active deficits makes the active normals horizontal. Thus either ||u_D||<1, or u_D is horizontal and cannot be parallel to Q-D. The apex Cauchy inequality is strict in both cases. This gives R>KH everywhere without invoking a separate edge theorem.

For a minimal three-point support the repair norm is in fact always strictly below one: a two-deficit norm equality would require beta proportional to (sqrt(2),1,1), making the supporting base right-isosceles, whereas its circumcenter is strictly inside its triangle.

This proves the strict supporting-plane theorem for every point in the closed tetrahedron. Numerical searches helped discover the construction; the proof uses only the identities and inequalities displayed here and the fully proved deficit norm theorem.

---

## Part VII. The classical triangle ingredient

### The weighted triangle ingredient

For three points \(A_i\) whose convex hull contains zero, put
\(r_i=\|A_i\|\) and \(d_{ij}=\operatorname{dist}(0,[A_i,A_j])\).
For all nonnegative weights \(x_i\),
\[
\sum_i x_i^2r_i\ge2\sum_{i<j}x_ix_jd_{ij}.           \tag{W}
\]
Here is a self-contained proof of the classical weighted triangle fact used
in the closed-face transfer.

First suppose the triangle is nondegenerate and zero is strictly inside.
Write \(A_i=r_i u_i\), \(\|u_i\|=1\). The three cyclic angular gaps
between these directions lie in \((0,\pi)\) and sum to \(2\pi\).
Set \(c_{ij}=\sqrt{(1+u_i\cdot u_j)/2}\), the cosine of the relevant
half gap. The elementary identity for three angles summing to \(\pi\)
gives
\[
c_{12}^2+c_{23}^2+c_{31}^2+2c_{12}c_{23}c_{31}=1.
\]
Therefore the symmetric matrix with diagonal 1 and off-diagonal entries
\(-c_{ij}\) is positive semidefinite: its order-two principal minors
are nonnegative and its determinant is zero. Applied to
\((x_i\sqrt{r_i})\), this gives
\[
\sum_i x_i^2r_i\ge
 2\sum_{i<j}x_ix_j\sqrt{r_ir_j}\,c_{ij}.
\]
The point
\((r_jA_i+r_iA_j)/(r_i+r_j)\) belongs to segment \(A_iA_j\) and has norm
\(2r_ir_jc_{ij}/(r_i+r_j)\le\sqrt{r_ir_j}\,c_{ij}\). This proves (W).

Boundary and degenerate cases follow by continuity. Explicitly, choose a
convex representation of zero, approximate its coefficients by strictly
positive coefficients, approximate the vertices by a nondegenerate triangle,
and translate the represented point to zero. The resulting interior
configurations converge to the original configuration. Distances to finite
convex hulls are continuous under convergence of their vertices.

The consequence used below is obtained by taking weights \((1,1,\sqrt2)\):
if \(0\in\operatorname{conv}(A,B,E)\), then
\[
\|A\|+\|B\|+2\|E\|
\ge2\operatorname{dist}(0,[A,B])
 +2\sqrt2\{\operatorname{dist}(0,[A,E])+
                 \operatorname{dist}(0,[B,E])\}.       \tag{W2}
\]

---

## Part VIII. Degeneracies, edges, and interior stationary points

### The interior transfer ingredients

Put K=2sqrt(2), R=sum ||V_i||, and H_cl=sum dist(0,F_i).

#### 1. Classical weighted triangle lemma and its applications

For three points A_i enclosing zero, let r_i=||A_i|| and d_ij=dist(0,[A_i,A_j]). For nonnegative x_i,

    sum_i x_i² r_i >= 2 sum_{i<j} x_i x_j d_ij.

The preceding weighted triangle proof establishes this directly, including boundary and degenerate cases. This is a classical ingredient, not a novelty claim.

In particular when ABE encloses zero,

    ||A||+||B||+2||E|| >= 2 dist(0,[A,B])
        +K (dist(0,[A,E])+dist(0,[B,E])).                   (W)

##### Coplanar configurations

Four coplanar points enclosing zero have at least two enclosing triples. If two vertices already enclose zero this is immediate; otherwise choose a strictly positive convex representation by a triangle, and vary along an affine dependence adding the remaining vertex until another coefficient becomes zero. Label the two enclosing triples ABC and ABD. Their common edge is AB. If zero is not on AB, the permissible third vertices for enclosing triangles on AB form the convex cone generated by -A,-B. Thus E=(C+D)/2 also makes ABE enclose zero. Two face distances vanish and the other two are bounded by the distances to BE and AE; R>=||A||+||B||+2||E||. Inequality (W) proves R>=K H_cl for every coplanar configuration, including repeated vertices.

##### Strict edge boundary and quantitative remainder

For Q on AB (translate Q=0), put s=||C||+||D||, d=abs(||C||-||D||), b=||C-D||. Applying (W) with E=C and E=D, using that each of the two nonzero-distance faces contains its relevant segment to either C or D, gives R-K H_cl>=d. Applying (W) with E=(C+D)/2 gives R-K H_cl>=s-sqrt(s²-b²+d²). Therefore

    R-K H_cl >= max(d, s-sqrt(s²-b²+d²)) >= b²/(2s)>0.

The last comparison follows by splitting at d=b²/(2s); b<=s and d<=s. Nondegeneracy gives positive b,s. The result includes vertices.

#### 2. Interior stationary reduction (analytic)

Translate P to zero and suppose V_1,...,V_4 are affinely independent and strictly enclose zero. Write r_j=||V_j||, h_i=dist(0,F_i)>0 and the unique nearest point X_i=h_i n_i=sum_j Q_ij V_j, with ||n_i||=1. The matrix Q has nonnegative entries, zero diagonal and row sums one. Projection optimality says

    n_i·V_j >= h_i (j!=i), with equality whenever Q_ij>0.

At a configuration stationary for the ratio c=H_cl/R under arbitrary vertex changes, differentiating the minima gives

    c V_j/r_j = sum_i Q_ij n_i.                             (S)
    c r_j = sum_i Q_ij h_i.                                 (R)

The envelope differentiation is valid even with a zero nearest-point coefficient, because the compact minimization over the coefficient simplex has a unique minimizer and h_i>0. We have 0<c<1 by bounding each face distance strictly below the average radius of its three vertices (strict triangle inequality at its centroid).

Every row has at least two positive entries: a singleton row gives h_i=r_j and contradicts (R) since c<1. Every column has at least two: a zero column contradicts (S), and a singleton column forces its normal parallel to V_j, which together with projection equality forces X_i=V_j, a forbidden singleton row.

If Q_ij=0 for i!=j, take the scalar product of (S) with V_i-V_j. Every contributing k differs from i,j and satisfies n_k·V_i>=h_k=n_k·V_j. Thus V_j·(V_i-V_j)>=0 and r_i²>=r_j²+||V_i-V_j||²>r_j². The off-diagonal zeros form directed paths, with at most one incoming and one outgoing edge per index and no cycles.

Write V,N for matrices with rows V_i,n_i. Then QV=D_h N, and (S) says Q^T N=c D_r^-1 V. Consequently the symmetric matrix M=Q^T D_h^-1 Q-c D_r^-1 annihilates V. The rank of V is 3 and the kernel of V^T is spanned by the strictly positive barycentric vector lambda of zero. Hence M=t lambda lambda^T. Some off-diagonal entry of Q^T D_h^-1 Q is positive since every row has two positive entries; t>0 and all off-diagonal entries are positive.

Two disjoint zero incidences i->j and k->l would make the (j,l) entry vanish: the only two possible contributing rows, i and k, each have a zero there. A directed path of length three contains two disjoint incidences. Thus up to relabeling there are only three patterns:

- all off-diagonal entries positive;
- Q_12=0, the sole off-diagonal zero;
- Q_12=Q_23=0, the only off-diagonal zeros.

#### 3. Excluding the partial patterns (analytic)

Geometric lemma: Suppose P lies strictly inside ABCD, projects onto line AB at B, and the closest point on triangle BCD lies in the relative interior of CD. Then the perpendicular feet on ABC and ABD cannot both lie in the relative interiors of those triangles.

Proof. Translate B=0, set A=a, P=p, p·a=0. Decompose C=b-sa, D=d-ta, b,d perpendicular to a. The foot onto plane ABC is theta b, where theta=(p·b)/||b||². Its barycentrics in ABC are (s theta,1-(1+s)theta,theta). The interior-foot condition implies s>0 and p·b<||b||². Analogously t>0 and p·d<||d||².

Set G=Gram(b,d), which is positive definite by nondegeneracy, and v=(s,t)>0. The interior representation of P projected onto a-perpendicular gives p=z_1 b+z_2 d, with z>0 and z_1+z_2<1. In particular (Gz)_1<G_11 and (Gz)_2<G_22. Write the edge foot X=y_1 C+y_2 D, y>0, y_1+y_2=1. Projection stationarity along CD and comparison with B yield

    Gz=(G+||a||² vv^T)y+tau 1,   tau=p·X-||X||²>=0.

If G_12>=G_11, the first component contradicts (Gz)_1<G_11, since v>0 and tau>=0. Similarly G_12<G_22. Thus G^-1 1>0 (use the explicit 2x2 inverse). Multiplication by 1^T G^-1 now gives

    z_1+z_2=1+||a||²(v^T y)1^T G^-1 v+tau 1^T G^-1 1>1,

contradiction. QED.

For either partial pattern from Section 2, rows 3 and 4 are full, so n_3,n_4 are perpendicular to V_1-V_2. Column 2 has Q_12=Q_22=0. Equation (S) implies V_2·(V_1-V_2)=0. Zero projects onto line V_1V_2 at V_2. Row 1 places its closest point on edge V_3V_4; rows 3,4 place the two other feet in their relative interiors. This is the forbidden geometry of the lemma.

Therefore all off-diagonal entries of Q are positive at every full interior stationary configuration. In particular **H_cl=H_pl there**. No interval arithmetic or numerical search enters Sections 1–3.

---

## Part IX. Facet stationary points and the analytic transfer

### Removing the facet-boundary certificate from the closed-face transfer

Research proof draft, 2026-12-12. All arguments below are analytic. They use no
finite partition, numerical inequality, interval arithmetic, or external
certificate.

#### 1. Statement

Let `T=conv(V_1,V_2,V_3,V_4)` be a nondegenerate tetrahedron and let `P` lie in the
relative interior of its face `conv(V_1,V_2,V_3)`. Translate `P` to zero. Write

\[
R=\sum_{j=1}^4 r_j,\quad r_j=\|V_j\|,\qquad
H=\sum_{i=1}^3 h_i,\quad
h_i=\operatorname{dist}(0,F_i)>0,
\]

where `F_i` is the closed face opposite `V_i`. The fourth face distance is zero.

**Facet stationary theorem.** If `H/R` is stationary under arbitrary small
changes of `V_4` and arbitrary small changes of `V_1,V_2,V_3` within their fixed
plane, then the closest point to zero on each of `F_1,F_2,F_3` belongs to the
relative interior of that triangular face.

Here the allowed changes keep zero in the relative interior of the base and
keep the tetrahedron nondegenerate; both are open conditions in these
coordinates. In particular, the theorem applies to a local maximum of `H/R`
on the stratum where the observation point is in a facet interior.

The fixed-plane version is sufficient: no stationarity condition for tilting
the base is needed.

#### 2. Projection coordinates and first variation

Let `E` be the two-dimensional linear plane of the base, let `Pi_E` be
orthogonal projection onto `E`, and choose its unit normal `e` with
`e dot V_4>0`. There is a unique positive barycentric relation

\[
\lambda_1V_1+\lambda_2V_2+\lambda_3V_3=0,
\qquad \lambda_j>0,\quad \sum_{j=1}^3\lambda_j=1.
\tag{2.1}
\]

For each side face write its nearest point as

\[
X_i=h_i n_i=\sum_{j=1}^4 Q_{ij}V_j,
\quad \|n_i\|=1,\quad Q_{ij}\geq0,\quad
Q_{ii}=0,\quad \sum_jQ_{ij}=1 \qquad(1\leq i\leq3).
\tag{2.2}
\]

The closest point and its barycentric coordinates are unique. Projection
optimality gives

\[
n_i\cdot V_j\geq h_i\quad(j\ne i),
\qquad n_i\cdot V_j=h_i\quad\hbox{if }Q_{ij}>0.
\tag{2.3}
\]

Because `h_i>0`, minimization over the compact coefficient simplex and the
uniqueness of its minimizer give the derivative

\[
\nabla_{V_j}h_i=Q_{ij}n_i.
\tag{2.4}
\]

This remains valid when a minimizing coefficient is zero. One can justify it
directly by comparing the minimizing coefficient vector before and after a
perturbation and using convergence to the unique original minimizer.

Put `c=H/R`. Stationarity therefore gives

\[
c\frac{V_j}{r_j}
 =\Pi_E\sum_{i=1}^3Q_{ij}n_i\qquad(1\leq j\leq3),
\tag{2.5}
\]

and the unrestricted apex equation

\[
c\frac{V_4}{r_4}=\sum_{i=1}^3Q_{i4}n_i.
\tag{2.6}
\]

Taking scalar products with the corresponding vertex and using (2.3) gives

\[
c r_j=\sum_{i=1}^3Q_{ij}h_i\qquad(1\leq j\leq4).
\tag{2.7}
\]

We have `0<c<1`. Indeed, comparison with the centroid of each side face gives

\[
H\leq \frac23(r_1+r_2+r_3)+r_4<R.
\tag{2.8}
\]

The final strict inequality uses `r_1+r_2+r_3>0`; strictness in the centroid
comparison itself is unnecessary.

##### Consequences for the supports

1. **Every row of `Q` has at least two positive entries.** A singleton row
   would have `Q_ij=1` and `h_i=r_j`; (2.7) would imply `c r_j>=r_j`, contrary
   to `c<1`.

2. **Every base column has at least one positive entry.** Otherwise (2.5)
   would give `V_j=0`, impossible for a vertex of a triangle whose relative
   interior contains zero.

3. **The apex column has at least two positive entries.** It cannot be zero
   by (2.6). If its only positive entry were `Q_i4`, equation (2.6) would make
   `n_i=V_4/r_4`. Projection equality would then give `h_i=r_4` and
   `X_i=V_4`. Uniqueness of barycentric coordinates in the face makes this a
   forbidden singleton row.

Consequently each row is either full on its three permitted columns, or has
exactly one additional zero. There is at most one zero in the apex column.

#### 3. A Gram obstruction valid on the boundary

**Lemma.** Let `ABCD` be a nondegenerate tetrahedron. Suppose `P` has a convex
representation in these four vertices in which the sum of the coefficients
of `A` and `B` is positive. Suppose also that:

- the projection of `P` onto line `AB` is `B`;
- the closest point to `P` on triangle `BCD` is in the relative interior of
  segment `CD`;
- the perpendicular feet on `ABC` and `ABD` lie in the relative interiors of
  those triangular faces.

These conditions are incompatible. The lemma allows zero coefficients in the
convex representation of `P`; in particular it applies when `P` lies in the
relative interior of `ABC` or `ACD`.

**Proof.** Translate `B` to zero and write

\[
A=a,\quad P=p,\quad p\cdot a=0,\qquad
C=b-sa,\quad D=d-ta,\qquad b,d\perp a.
\]

Nondegeneracy makes `b,d` linearly independent. The foot onto plane `ABC` is
`theta b`, where `theta=(p dot b)/||b||^2`; its coefficients at `A,B,C` are

\[
s\theta,\quad 1-(1+s)\theta,\quad\theta.
\]

Its relative-interior assumption implies `s>0` and `p dot b<||b||^2`.
Likewise `t>0` and `p dot d<||d||^2`.

Let `G` be the positive-definite Gram matrix of `b,d` and let `v=(s,t)^T>0`.
Project the convex representation of `P` onto `a`-perpendicular to obtain

\[
p=z_1b+z_2d,\qquad z_1,z_2\geq0,\qquad z_1+z_2<1.
\tag{3.1}
\]

The preceding inequalities say `(Gz)_1<G_11` and `(Gz)_2<G_22`.

Write the edge foot as `X=y_1 C+y_2 D`, where `y_1,y_2>0` and
`y_1+y_2=1`. Projection stationarity along `CD` gives
`(p-X) dot C=(p-X) dot D=tau`, with

\[
\tau=(p-X)\cdot X=p\cdot X-\|X\|^2\geq0.
\]

The last sign follows by comparison with the vertex `B=0` in the projection
inequality for triangle `BCD`. Decomposing into the `a` and
`a`-perpendicular components gives

\[
Gz=(G+\|a\|^2vv^T)y+\tau\mathbf1.
\tag{3.2}
\]

If `G_12>=G_11`, the first component of (3.2) is strictly greater than or
equal to `G_11`, a contradiction: the term
`||a||^2 s(v dot y)` is strictly positive. Similarly `G_12<G_22`. Thus

\[
G^{-1}\mathbf1
=\frac1{\det G}(G_{22}-G_{12},G_{11}-G_{12})^T>0.
\]

Multiplying (3.2) by `1^T G^{-1}` gives

\[
z_1+z_2
=1+\|a\|^2(v\cdot y)\mathbf1^TG^{-1}v
  +\tau\mathbf1^TG^{-1}\mathbf1>1,
\]

contradicting (3.1). This proof uses only `z_1,z_2>=0`, not their strict
positivity. QED.

#### 4. Zeros among base indices

Draw an arrow `i -> j` for an additional zero `Q_ij=0` with
`i,j in {1,2,3}` and `i!=j`. Each index has at most one outgoing arrow by
the row support bound, and at most one incoming arrow by the base column
support bound.

For such an arrow, take the scalar product of (2.5) for column `j` with
`V_i-V_j`, which lies in `E`. Every contributing row differs from `i,j`.
For that row, projection optimality gives
`n_k dot V_i>=h_k=n_k dot V_j`. Therefore

\[
V_j\cdot(V_i-V_j)\geq0,
\qquad
r_i^2\geq r_j^2+\|V_i-V_j\|^2>r_j^2.
\tag{4.1}
\]

There are no directed cycles. On three indices the nonempty zero graph is
therefore a single arrow or a directed path of length two.

We will use the following immediate consequence of the Gram lemma:

**Full complementary row rule.** If `Q_ij=0` for distinct base indices
`i,j`, and the row `k` at the remaining base index is full, the stationary
configuration is impossible.

Indeed column `j` has only row `k`. Both `V_i,V_j` belong to the full face
`F_k`, so its normal is perpendicular to `V_i-V_j`. Equation (2.5) gives
`V_j dot(V_i-V_j)=0`. Thus zero projects onto line `V_i V_j` at `V_j`.
Row `i` has its foot in the relative interior of `V_k V_4`; the base face
`V_i V_j V_k` has foot zero in its relative interior; and `F_k` has its foot
in its relative interior. Apply the lemma with

\[
(A,B,C,D)=(V_i,V_j,V_k,V_4),\qquad P=0.
\]

The convex representation of `P` uses the three base vertices positively,
so the required sum of the coefficients of `A,B` is positive.

#### 5. The apex equation excludes disjoint support gaps

Define

\[
A_{j4}=\sum_{i=1}^3\frac{Q_{ij}Q_{i4}}{h_i}
\quad(1\leq j\leq4).
\]

Substitute (2.2) into the apex equation (2.6):

\[
\sum_{j=1}^3 A_{j4}V_j+
  (A_{44}-c/r_4)V_4=0.
\tag{5.1}
\]

The normal component gives `A_44=c/r_4`. The base vertices have rank two
and their positive relation (2.1) spans their kernel, so

\[
A_{j4}=a\lambda_j\qquad(j=1,2,3)
\tag{5.2}
\]

for some scalar `a`. At least one `A_j4` is positive: take a row with a
positive apex entry; it has another positive entry at a base vertex by the
row support bound. Thus `a>0`, and

\[
A_{14},A_{24},A_{34}>0.
\tag{5.3}
\]

In particular, if `Q_14=0`, then `Q_24,Q_34>0` and

\[
A_{24}=Q_{32}Q_{34}/h_3>0,
\qquad
A_{34}=Q_{23}Q_{24}/h_2>0.
\tag{5.4}
\]

Hence `Q_32,Q_23>0`. Rows 2 and 3 can then only fail to be full by having
`Q_21=0` or `Q_31=0`, respectively.

#### 6. Exhaustion of the supports

There are just two cases.

##### Case A: all three apex entries are positive

Every additional zero is an arrow between base indices. If one exists,
the zero graph is a single arrow or a directed path of length two. Select
the first arrow of that path (or the sole arrow). Its complementary row
has no additional zero and is full. The full complementary row rule gives
a contradiction. Thus every row is full.

##### Case B: one apex entry vanishes

Relabel so that `Q_14=0`. Row 1 is supported positively on base vertices
2 and 3. Section 5 shows that the only possible other zeros are `Q_21`
and `Q_31`. They cannot both vanish because base column 1 is nonzero.
If one vanishes, its complementary row is full and the rule from Section 4
gives a contradiction.

It remains that rows 2 and 3 are both full. Their normals are perpendicular
to `V_1-V_4`. Since the apex equation uses only these two normals,

\[
V_4\cdot(V_1-V_4)=0.
\]

Apply the Gram lemma with

\[
(A,B,C,D)=(V_1,V_4,V_2,V_3),\qquad P=0.
\]

The foot on `BCD=F_1` is in the relative interior of `CD`, and the feet on
`ABC=F_3` and `ABD=F_2` are in their relative interiors. Zero has positive
coefficients at `A,C,D` and coefficient zero at `B`; the coefficient of
`A` is positive, as required. This is again impossible.

Case B never occurs. The facet stationary theorem follows.

#### 7. Consequence: an analytic transfer without the facet certificate

Let

\[
H_{\rm cl}(T,P)=\sum_i\operatorname{dist}(P,F_i),
\qquad
H_{\rm pl}(T,P)=\sum_i\operatorname{dist}(P,\operatorname{aff}F_i).
\]

Use the following two previously proved analytic facts:

- For four coplanar points enclosing `P`, including degenerate or repeated
  points, `R>=2 sqrt(2) H_cl`. For a nondegenerate tetrahedron and `P` on
  an edge or at a vertex the inequality is strict, with the quantitative
  edge remainder from Part VIII.
- At a full interior stationary configuration for `H_cl/R`, every face
  foot is in the relative interior of its face. This is the interior
  stationary theorem proved in Part VIII, Sections 2–3.

**Transfer theorem.** For every `0<kappa<=2 sqrt(2)`, the following two
universal statements are equivalent:

1. `R>=kappa H_pl` for every nondegenerate tetrahedron and every point in it.
2. `R>=kappa H_cl` for every nondegenerate tetrahedron and every point in it.

The reverse implication follows from `H_pl<=H_cl`. For the forward
implication, translate the observation point to zero and normalize `R=1`.
The set of ordered four-tuples enclosing zero is compact, and the closed
face distance sum is continuous on it, including all degeneracies. A
counterexample to statement 2 therefore gives a global maximum

\[
\max H_{\rm cl}>1/\kappa\geq1/(2\sqrt2).
\]

The coplanar theorem excludes degenerate maximizing tetrahedra, and the
strict edge theorem excludes observation points on edges or at vertices.
If the maximizing point is in a facet interior, the facet stationary
theorem just proved puts all side feet in their relative interiors; the
remaining face distance is zero. Thus `H_cl=H_pl`.
If the maximizing point is in the tetrahedron interior, the earlier
interior stationary theorem gives the same equality. Both possibilities
contradict statement 1.

If the supporting-plane statement is initially known only for observation
points strictly inside the tetrahedron, its nonstrict version on the
boundary follows by continuity, and the same proof applies.

**Strict interior corollary.** If `R>2 sqrt(2) H_pl` holds for every
nondegenerate tetrahedron and strictly interior observation point, then
`R>2 sqrt(2) H_cl` holds for every such tetrahedron and point. First obtain
the nonstrict closed-face theorem as above. An interior equality would
then be a global maximizer; the interior stationary theorem gives
`H_cl=H_pl`, contradicting the strict plane bound.

**Strictness on the boundary.** If the supporting-plane inequality is
strict also at boundary observation points, the same stationary argument
and the strict edge theorem give strictness for closed faces there as
well. Strictness on the boundary is not asserted here from an
interior-only strict supporting-plane hypothesis.

#### 8. Application to the analytic supporting-plane theorem

The transfer theorem itself uses no deficit lemma or computation. The
supporting-plane theorem is now established analytically in the preceding
part. Consequently the transfer applies at the sharp constant. The conclusion
below explains explicitly why strictness also holds on the closed boundary.

#### Appendix. A support restriction in arbitrary dimension

The mixed-entry positivity argument in Section 5 works for every simplex
of dimension `n>=2`. Let `V_1,...,V_n` span a facet plane `E` through zero and strictly enclose
zero within `E`; let `V_{n+1}` lie outside `E`. Write the positive base
relation as `sum_{j=1}^n lambda_j V_j=0`, with `sum lambda_j=1`.
For its `n` side facets use the same notation

\[
X_i=h_i n_i=\sum_{j=1}^{n+1}Q_{ij}V_j,
\quad Q_{ii}=0,\quad Q_{ij}\geq0,\quad\sum_jQ_{ij}=1.
\]

Suppose `H/R`, where `H=sum_{i=1}^n h_i` and `R=sum r_j`, is
stationary for changes of the apex and for changes of the base vertices
within `E`. Then, exactly as before,

\[
c\frac{V_{n+1}}{r_{n+1}}=\sum_iQ_{i,n+1}n_i,
\qquad c r_j=\sum_iQ_{ij}h_i.
\]

The centroid comparison gives

\[
H\leq\frac{n-1}{n}\sum_{j=1}^n r_j+r_{n+1}<R,
\]

so singleton rows are impossible. In particular an apex-positive row has
another positive entry at a base vertex. Define

\[
A_{j,n+1}=\sum_{i=1}^n\frac{Q_{ij}Q_{i,n+1}}{h_i}.
\]

Substitution into the apex equation and projection normal to `E` give

\[
A_{n+1,n+1}=c/r_{n+1},\qquad
\sum_{j=1}^n A_{j,n+1}V_j=0.
\]

Since the base relation has a one-dimensional kernel and at least one
mixed entry is positive,

\[
A_{j,n+1}=a\lambda_j>0\qquad(1\leq j\leq n)
\]

for some `a>0`. Consequently **each base vertex and the apex occur
together with positive coefficients in the nearest-point representation
on at least one side facet**. This support restriction is independent of
the tetrahedron-specific Gram obstruction and needs no computational
verification. It does not by itself say that every side-face foot is
interior when `n>3`.

---

## Part X. Strictness, sharpness, and consequences

### Conclusion, sharpness, and constructive corollary

The deficit norm theorem proves the hypothesis used in the minimum-enclosing-
ball construction. Thus the supporting-plane inequality is now established
strictly for every point of every nondegenerate tetrahedron, with no
computational input. Applying the analytic transfer theorem with
\(\kappa=2\sqrt2\) gives the nonstrict closed-face bound.

To obtain strictness, suppose a nondegenerate tetrahedron had equality for
closed faces. Translate the observation point to zero and normalize the
vertex-distance sum to one. The nonstrict theorem and the coplanar bound
make this an absolute maximum of the closed-face sum on the compact space
of enclosing four-tuples. An edge or vertex is excluded by the strict edge
remainder. A facet-interior point is covered by the facet stationary theorem;
a strictly interior point is covered by the interior stationary theorem.
Both put all positive-distance nearest points in their faces' relative
interiors, so the closed-face sum equals the supporting-plane sum. This
contradicts the strict supporting-plane theorem. Therefore (T) is strict
for **all** \(P\in T\), including the boundary.

#### Optimality of the constant

For \(\varepsilon>0\), take
\[
A=(-1,0,0),\quad B=(1,0,0),\quad
C=(0,1,\varepsilon),\quad D=(0,1,-\varepsilon),\quad P=0.
\]
This tetrahedron is nondegenerate. The two faces containing \(AB\) have
distance zero. The perpendicular feet on the other two faces are
\((\pm1/2,1/2,0)\), with positive face barycentric coordinates
\((1/2,1/4,1/4)\), and each distance is \(1/\sqrt2\). Hence
\[
H_{\rm cl}=H_{\rm pl}=\sqrt2,\qquad
R=2+2\sqrt{1+\varepsilon^2},\qquad
\frac R{H_{\rm cl}}\longrightarrow2\sqrt2.
\]
For a strictly interior observation point use
\(P_\varepsilon=(0,\varepsilon^2,0)\), \(0<\varepsilon<1\). Its
tetrahedral barycentric coordinates are
\(((1-\varepsilon^2)/2,(1-\varepsilon^2)/2,
\varepsilon^2/2,\varepsilon^2/2)\), all positive. Each individual distance
changes by at most \(\varepsilon^2\), so the same limit follows.
No constant larger than \(2\sqrt2\) works in either version.
This classical degeneration is not claimed as a new construction.

#### Four explicit vectors certify every tetrahedron

The supporting-plane proof is constructive. For any tetrahedron it supplies
four vectors \(u_i\) with \(\|u_i\|\le1\) such that, for every vertex
\(V_j\),
\[
\sum_i(V_j-V_i)\cdot u_i\ge2\sqrt2\,H_j,
\]
where \(H_j\) is the altitude from \(V_j\) to its opposite supporting
plane. Affine interpolation and Cauchy's inequality then certify every
observation point simultaneously. The construction uses the minimum enclosing
ball, a selected base circumcenter, and the explicit deficit repair vector.
It does not solve a numerical optimization problem or select a certificate
from a table of shape regions.

The closed-face extension is proved by the separate extremal argument above.
The transfer holds for every \(0<\kappa\le2\sqrt2\), and the mixed-support
identity in the facet stationary proof extends to arbitrary simplex
dimension. No unrestricted higher-dimensional Kazarinoff constant is asserted.

#### Verification status

All algebraic identities and inequalities used as premises are printed in
this document. Separate proof audits checked the norm lifting, all box
boundary patterns, the minimum-enclosing-ball cases, strictness, and the
interior/facet stationary reductions. Exact symbolic expansion was used to
cross-check the printed polynomial identities; their proofs remain the
displayed finite expansions, rational comparisons, and concavity arguments.
No numerical search or external certificate is invoked.

The manuscript remains a research proof draft. It has not been checked by a
Lean kernel or independently reviewed by a human referee. The claims of
mathematical novelty remain subject to a fuller priority review.

