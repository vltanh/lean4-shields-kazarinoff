# Exact boundary certificates for the reciprocal singleton cut

Research note, 2026-12-13. These are analytic boundary results for the
scalar singleton-cut reduction. They do **not** establish the full scalar
lemma, exhaust its minimizing strata, or prove the unrestricted `5/2`
inequality. No Lean compilation or elaboration was run.

## 1. Domain and statement

Assume

\[
0\le a\le b\le c\le d,\qquad a+b+c+d=1,
\qquad x,y,z>0,
\]

\[
\max(b-a,d-c)\le x\le a+b,
\]

\[
\max(c-a,d-b)\le y\le a+c,
\]

\[
d-a\le z\le\min(a+d,b+c),
\tag{1}
\]

and

\[
x^2+y^2+z^2=a^2+b^2+c^2+d^2,
\qquad R=\frac1x+\frac1y+\frac1z\ge10.
\tag{2}
\]

Write

\[
F=\frac b x+\frac c y+\frac d z.
\]

**Theorem.** If at least one of

\[
x=b-a,\quad x=d-c,\quad y=c-a,\quad y=d-b,
\quad z=d-a
\tag{3}
\]

holds, then `F>=5/2`.

The additional order `x<=y<=z`, present in the main reduction, is not
needed for this boundary theorem. The direct-difference cases do not use
(2). The case `x=d-c` uses the reciprocal bound but not the squares
identity. Both parts of (2) are used, in separate subcases, for `y=d-b`.

The bounds in (1) imply `d<=a+b+c`, because `d-a<=z<=b+c`.
They also imply `b>0`. If `a=0`, the three direct upper bounds give
`F>=3`, so the proofs below can assume `a>0` whenever division by `a`
is used.

## 2. The three direct differences

This argument was developed independently in the companion
[`reciprocal_cut_reduction.md`](reciprocal_cut_reduction.md).

Suppose the denominator paired with one of `b,c,d`, denoted here by `D`,
is `D-a`. Denote the other two nonpivot weights by `B,C`. Normalize by
`a`, so the pivot is `1` and `B,C,D>=1`. Since every weight is at most
the sum of the other three,

\[
D\le1+B+C.
\]

The other two direct upper caps give

\[
F\ge\frac{B}{1+B}+\frac{C}{1+C}+\frac{D}{D-1}
\ge1+\frac{B}{1+B}+\frac{C}{1+C}+\frac1{B+C}.
\]

The last expression is at least `5/2`, by the exact identity

\[
\frac{B}{1+B}+\frac{C}{1+C}+\frac1{B+C}-\frac32
=
\frac{(B+C+2)(B-1)(C-1)}
 {2(B+C)(B+1)(C+1)}\ge0.
\tag{4}
\]

Thus `x=b-a`, `y=c-a`, and `z=d-a` are all covered.

For positive weights, the first two cases are strict: a nonlargest
weight cannot equal the sum of the other three. Equality in the last
case requires

\[
a=b,\qquad d=a+b+c=2a+c.
\]

The squares identity and direct upper caps then force

\[
x=2a,\qquad y=z=a+c.
\]

Writing `v=c/a>=1`, the normalization gives

\[
R=6+v+\frac4{1+v}.
\]

Therefore `R>=10` is equivalent to `v>=3` in this equality family.
The direct-lower cases are not generally forced to coincide with one
another; the displayed equalities describe the possible equality case
of the bound, not all points on these boundaries.

## 3. The opposite difference `x=d-c`

Normalize by `c` and write

\[
u=\frac bc\in(0,1],\qquad
v=\frac ac\le u,\qquad
t=\frac{d-c}{c}>0.
\]

The upper bound `x<=a+b` gives `t<=v+u<=2u`.
Both remaining denominators, divided by `c`, are at most `1+u`:

\[
\frac yc\le v+1\le u+1,
\qquad \frac zc\le u+1.
\]

Consequently

\[
F\ge L_1:=\frac ut+\frac{2+t}{1+u}.
\tag{5}
\]

For a second bound use

\[
F=bR+\frac{c-b}{y}+\frac{d-b}{z}.
\]

The coefficients in the last two terms are nonnegative. Moreover
`1/c=v+u+2+t<=2u+2+t`. Hence `R>=10` gives

\[
F\ge L_2:=\frac{10u}{2+2u+t}
              +\frac{2+t-2u}{1+u}.
\tag{6}
\]

The two exact factorizations are

\[
L_1-\frac52
=
\frac{(t-(1+u)/2)(t-2u)}{t(1+u)},
\tag{7}
\]

\[
L_2-\frac52
=
\frac{(t-(1+u)/2)(t+2-2u)}{(1+u)(2+2u+t)}.
\tag{8}
\]

If `t<=(1+u)/2`, (7) is nonnegative because `t<=2u`.
If `t>=(1+u)/2`, (8) is nonnegative because `u<=1`.
This proves the desired bound throughout this boundary.

## 4. The opposite difference `y=d-b`

Normalize by `b` and write

\[
u=\frac ab\in[0,1],\qquad
v=\frac cb\ge1,\qquad
t=\frac{d-b}{b}>0,
\qquad X=\frac xb,\quad Z=\frac zb.
\]

Then

\[
F=\frac1X+\frac vt+\frac{1+t}{Z},
\qquad X\le u+1\le2,
\qquad Z\le v+1,
\qquad t\le u+v\le v+1.
\tag{9}
\]

The normalized reciprocal and squares bounds are

\[
\frac1X+\frac1t+\frac1Z
\ge\frac{10}{u+v+2+t}
\ge\frac{10}{v+3+t},
\tag{10}
\]

\[
X^2+Z^2=u^2+v^2+2+2t\le v^2+3+2t.
\tag{11}
\]

### 4.1. The range `t<=v`

The upper caps in (9) give

\[
F\ge\frac12+\frac vt+\frac{1+t}{v+1}.
\]

Its difference from `5/2` factors as

\[
\frac vt+\frac{1+t}{v+1}-2
=
\frac{(t-v)(t-v-1)}{t(v+1)}\ge0.
\tag{12}
\]

Henceforth write `t=v+s`, where `0<=s<=1`.

### 4.2. The range `1<=v<=5/2`

Equations (9)--(10) give

\[
F\ge L:=\frac{10}{v+3+t}+\frac{v-1}{t}
                         +\frac{t}{v+1}.
\tag{13}
\]

After putting `t=v+s`, the numerator of `L-5/2` over the positive
denominator `2t(v+1)(v+3+t)` is

\[
\begin{aligned}
N(v,s)={}&2s^3+3s^2v+s^2-3sv^2+2sv+3s\\
         &{}-2v^3+7v^2+v-6.
\end{aligned}
\tag{14}
\]

Set `q=2(v-1)/3`, so `0<=q<=1`. The following four-term polynomial
identity proves `N>=0`:

\[
N=(1-q)^3 B_0+3q(1-q)^2 B_1
       +3q^2(1-q)B_2+q^3 B_3,
\tag{15}
\]

where

\[
\begin{aligned}
B_0&=2s(s+1)^2,\\
B_1&=\frac{(s+3)(4s^2-s+3)}2,\\
B_2&=\frac{8s^3+28s^2-17s+39}4,\\
B_3&=\frac{8s^3+34s^2-43s+36}4.
\end{aligned}
\tag{16}
\]

For `0<=s<=1`, all four coefficients are nonnegative. In detail,
`4s^2-s+3>=2`, `8s^3+28s^2-17s+39>=22`, and

\[
34s^2-43s+36
=34(s-1/2)^2-9s+55/2\ge37/2.
\]

Thus (13) is at least `5/2`.

### 4.3. The range `v>=5/2`

Let

\[
T=v^2+3+2t,\qquad A=T-4=v^2+2t-1>0.
\]

We first show

\[
A^{3/2}\ge8(1+t).
\tag{17}
\]

Indeed `v>=5/2` and `t>=v>=5/2`. With `q=t-5/2>=0`,

\[
A\ge\frac{41}{4}+2q,
\qquad 1+t=\frac72+q,
\]

and the exact identity

\[
\left(\frac{41}{4}+2q\right)^3
-64\left(\frac72+q\right)^2
=
8q^3+59q^2+\frac{1459}{8}q+\frac{18745}{64}>0
\tag{18}
\]

proves (17).

For `0<X<=2`, the function

\[
\phi(X)=\frac1X+\frac{1+t}{\sqrt{T-X^2}}
\]

is nonincreasing. Its derivative is

\[
\phi'(X)=-\frac1{X^2}
    +\frac{(1+t)X}{(T-X^2)^{3/2}}\le0,
\]

because `T-X^2>=A` and (17) imply
`(T-X^2)^(3/2)>=8(1+t)>=(1+t)X^3`.
Using (11), followed by this monotonicity, gives

\[
F\ge\phi(X)+\frac vt
\ge\frac12+\frac vt+\frac{1+t}{\sqrt A}.
\tag{19}
\]

The last expression is at least `5/2`. To verify this, recall `t=v+s`
with `0<=s<=1`. Both sides of

\[
\frac{1+t}{\sqrt A}\ge\frac{2t-v}{t}
\]

are positive, and after squaring and clearing positive denominators the
required inequality is exactly

\[
\begin{aligned}
t^2(1+t)^2-(2t-v)^2A
=(1-s)\bigl(&2v^2(1-s)\\
            &{}+2vs(3-2s)+s^2(5-s)\bigr)\ge0.
\end{aligned}
\tag{20}
\]

This completes the last lower-boundary case and the theorem. ∎

## 5. The opposite upper cap with a minimum-weight tie

**Theorem.** Under (1)--(2), if `a=b` and `z=b+c`, then `F>=5/2`.

Since `x>0` and `x<=a+b`, the common value `a=b` is positive.
Normalize it to `1`, and write

\[
c=v\ge1,\qquad d=v+1+t,\qquad z=v+1.
\]

The two bounds on `z` imply `-1<=t<=1`. The remaining pair bounds and
squares identity become

\[
0<x\le2,\qquad v+t\le y\le v+1,
\]

\[
x^2+y^2=T:=1+(v+1+t)^2-2v.
\tag{21}
\]

In particular, `x^2<=2+2t`, so `t>-1`.
The reciprocal and objective formulas in this normalization are

\[
\frac1x+\frac1y+\frac1{v+1}
\ge\frac{10}{2v+3+t},
\tag{22}
\]

\[
F=\frac1x+\frac vy+1+\frac{t}{v+1}.
\tag{23}
\]

### 5.1. The range `v>=2`: an unconditional endpoint bound

Put

\[
X_0=\sqrt{2+2t},\qquad Y_0=v+t.
\]

Then `x<=X_0`, and `T-X_0^2=Y_0^2`.
For `0<X<=X_0`, the ratio `sqrt(T-X^2)/X` is at least `Y_0/X_0`.
The identity

\[
(v+t)^2-4(v-1)(1+t)=(t-v+2)^2
\]

shows

\[
\frac{Y_0^2}{X_0^2}\ge2(v-1)\ge v\ge1.
\]

It follows that `(Y_0/X_0)^3>=v`, and therefore

\[
\psi(X)=\frac1X+\frac v{\sqrt{T-X^2}}
\]

is nonincreasing on `(0,X_0]`: its derivative is

\[
\psi'(X)=-\frac1{X^2}
   +\frac{vX}{(T-X^2)^{3/2}}\le0.
\]

Consequently

\[
F\ge f(t):=
\frac1{\sqrt{2+2t}}+\frac v{v+t}+1+\frac t{v+1}.
\tag{24}
\]

This bound is at least `5/2` without using (22). Indeed, throughout
`-1<t<=1` and `v>=2`,

\[
\begin{aligned}
f'(t)
&=-\frac1{(2+2t)^{3/2}}-\frac v{(v+t)^2}+\frac1{v+1}\\
&\le-\frac18+\frac1{(v+1)^2}
\le-\frac18+\frac19<0.
\end{aligned}
\]

Thus `f(t)>=f(1)=5/2`. The movement to the endpoint in (24) need not
preserve the reciprocal constraint, because the endpoint estimate is
unconditional.

### 5.2. The range `1<=v<=2`: a reciprocal-bound split

From (22), `v-1>=0`, and `y<=v+1`,

\[
F\ge L:=\frac{10}{2v+3+t}+\frac{2v+t-1}{v+1}.
\tag{25}
\]

The exact factorization is

\[
L-\frac52
=
\frac{(2t-v+1)(t+2v-1)}
 {2(v+1)(2v+3+t)}.
\tag{26}
\]

This proves the result whenever `t>=(v-1)/2`.

It remains to consider

\[
1\le v\le2,\qquad -1<t\le\frac{v-1}{2}.
\tag{27}
\]

### 5.3. The remaining compact range: an explicit positive certificate

For all `x,y,v>0`, the elementary sum-of-squares identity

\[
\begin{aligned}
&(y+vx)^2(x^2+y^2)-(v^2+6v+1)x^2y^2\\
&\hspace{1cm}=(y^2-vx^2)^2+2vxy(x-y)^2\ge0
\end{aligned}
\tag{28}
\]

gives

\[
\left(\frac1x+\frac vy\right)^2
\ge\frac{v^2+6v+1}{T}.
\tag{29}
\]

Set

\[
p=v+1\in[2,3],\qquad
h=\frac{p-2}{2}-t\in[0,p/2].
\]

Then `T=(p+t)^2-2p+3`. We claim

\[
P:=4p^2(p^2+4p-4)
 -(3p-2t)^2\bigl((p+t)^2-2p+3\bigr)>0.
\tag{30}
\]

Here is an explicit identity proving the claim:

\[
\begin{aligned}
P={}&20+(p-2)(3-p)(5p^2+7p+6)\\
 &{}+hC(p)+h^2(12p^2+12p-36)\\
 &{}+h^2(p-2h)(8-p+2h),
\end{aligned}
\tag{31}
\]

where

\[
\begin{aligned}
C(p)&=-6p^3+38p^2+4p-40\\
&=6p^2(3-p)+20(p^2-4)+4(p-2)+48.
\end{aligned}
\tag{32}
\]

Every term on the right of (31) is nonnegative, and its first term is
`20`. In particular, `P>=20>0`.

Both `1/x+v/y` and `(3p-2t)/(2p)` are positive. Equations (29)--(30)
therefore imply

\[
\frac1x+\frac vy>\frac{3p-2t}{2p}
=\frac32-\frac tp.
\]

Substitution into (23) gives `F>5/2` in the remaining compact range.
This completes the opposite-upper theorem. ∎

## 6. Scope of the combined boundary results

This note supplies all five lower-boundary certificates and the
opposite-upper case `a=b`, `z=b+c`. The latter was the remaining minimum-weight tie in the companion
minimizer reduction.
The all-strata reduction, including direct upper caps, other stationary
strata, and attainment/constraint qualification, belongs to
[`reciprocal_cut_reduction.md`](reciprocal_cut_reduction.md). The boundary
proofs here do not by themselves establish that reduction or the
unrestricted tetrahedron inequality.
