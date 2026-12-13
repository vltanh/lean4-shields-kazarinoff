# The orthogonal row at a pendant minimum pivot

Research proof, 2026-12-13. This note closes one scalar row condition in
the all-obtuse sparse-graph analysis. The proof consists of explicit
inequalities and one-variable monotonicity arguments. It has no numerical
search premise. No Lean compilation, elaboration, build, test, or CI was
run. The unrestricted sharp `5/2` theorem is not asserted here.

## 1. Statement and geometric use

Let

\[
b,c\ge1,\qquad d>1,\qquad
x=\sqrt{1+b^2},\quad y=\sqrt{1+c^2},\quad z=\sqrt{d^2-1}.
\]

Assume

\[
z^2\le b^2+c^2,
\tag{1}
\]

and

\[
R=(1+b+c+d)\left(\frac1x+\frac1y+\frac1z\right)\le10.
\tag{2}
\]

Then

\[
\boxed{\frac c z+\frac d y>\frac{39}{20}.}
\tag{3}
\]

This applies when an all-obtuse normal configuration has a minimum
balancing weight at a pendant vertex: scale that weight to one and let
its unique neighbor have weight `d`. The other two weights are `b,c`.
The complete core-graph conditions in that application are

\[
|b^2-c^2|+1\le d^2\le b^2+c^2+1.
\]

Only the upper inequality is needed below. The row at `b`, which is not
attached to the pivot, has the uniform-star certificate coefficient

\[
\frac c z+\frac d y+\frac{\sqrt{11}}6
>\frac{39}{20}+\frac{11}{20}=\frac52,
\]

because `sqrt(11)>33/10`. Interchanging `b,c` proves the same conclusion
for the other row not attached to the pivot. This is the orthogonal-row
part of the pendant-pivot certificate.

## 2. A pure-star estimate near equal leaf weights

We first prove an estimate used at both boundary reductions.

**Lemma.** If `B,C>=1` and `B^2+C^2<=64/25`, and

\[
D=\sqrt{1+B^2+C^2},
\]

then

\[
(1+B+C+D)
\left(\frac1{\sqrt{1+B^2}}+
      \frac1{\sqrt{1+C^2}}+
      \frac1{\sqrt{B^2+C^2}}\right)>10.
\tag{4}
\]

**Proof.** Put

\[
X_1=\sqrt{1+B^2},\quad X_2=\sqrt{1+C^2},
\quad X_3=\sqrt{B^2+C^2}.
\]

Since `X_1^2+X_2^2+X_3^2=2D^2`, two applications of
Cauchy--Schwarz give

\[
\sum_i\frac1{X_i}\ge\frac9{\sum_iX_i}
\ge\frac9{\sqrt6D}=\frac{3\sqrt6}{2D}.
\tag{5}
\]

Also `(B-1)(C-1)>=0` implies

\[
B^2+C^2\le(B+C-1)^2+1,
\]

so

\[
1+B+C\ge2+\sqrt{B^2+C^2-1}.
\]

Set `q=sqrt(B^2+C^2-1)`. Then

\[
1\le q\le\frac{\sqrt{39}}5,
\qquad D=\sqrt{q^2+2}.
\]

The function `(2+q)/sqrt(q^2+2)` is nonincreasing for `q>=1`, since
its derivative is `2(1-q)/(q^2+2)^(3/2)`. Consequently

\[
\frac{1+B+C}{D}
\ge\frac{2+q}{\sqrt{q^2+2}}
\ge\frac{10+\sqrt{39}}{\sqrt{89}}.
\tag{6}
\]

Combining (5)--(6), the left side of (4) is at least

\[
\frac{3\sqrt6}{2}
\left(1+\frac{10+\sqrt{39}}{\sqrt{89}}\right)>10.
\tag{7}
\]

Here is an entirely explicit check of the strict endpoint comparison.
Because both sides are positive, the inequality

\[
\frac{10+\sqrt{39}}{\sqrt{89}}
>\frac{10\sqrt6}{9}-1
\]

can be squared. After multiplication by positive denominators and
collection of terms, it is equivalent to

\[
534\sqrt6+54\sqrt{39}>1645.
\]

The two simple estimates

\[
\sqrt6>\frac{218}{89},\qquad
\sqrt{39}>\frac{337}{54}
\]

prove this, since `534=6*89` and `6*218+337=1645`. Their squared
comparisons are, respectively,

\[
6\cdot89^2=47526>47524=218^2,
\qquad
39\cdot54^2=113724>113569=337^2.
\]

This proves the lemma. ∎

## 3. A small row value forces `c<6/5`

For the rest of the proof, suppose for a contradiction that

\[
L:=\frac c z+\frac{\sqrt{1+z^2}}{\sqrt{1+c^2}}
\le\frac{39}{20}.
\tag{8}
\]

Put

\[
\alpha=\frac c{\sqrt{1+c^2}},\qquad
t=\frac z{\sqrt{1+c^2}}.
\]

Then

\[
L=F(\alpha,t),\qquad
F(\alpha,t)=\frac\alpha t+\sqrt{t^2+1-\alpha^2}.
\]

For fixed `t>0`, the function `F` increases strictly with `0<alpha<1`.
Indeed

\[
\frac{\partial F}{\partial\alpha}
=\frac1t-\frac\alpha{\sqrt{t^2+1-\alpha^2}}>0,
\]

because

\[
t^2+1-\alpha^2-\alpha^2t^2
=(1-\alpha^2)(1+t^2)>0.
\]

If `c>=6/5`, then `alpha>=6/sqrt(61)`. Set

\[
c_0=\frac65,\qquad y_0=\frac{\sqrt{61}}5,
\qquad z_0=t y_0>0.
\]

The monotonicity just proved gives

\[
L\ge\frac{c_0}{z_0}+\frac{\sqrt{1+z_0^2}}{y_0}.
\]

The unit vector `(4/5,3/5)` supplies
`sqrt(1+z_0^2)>=(4z_0+3)/5`. Applying the two-term arithmetic--geometric
mean inequality now yields

\[
L\ge
2\sqrt{\frac{24}{5\sqrt{61}}}+\frac3{\sqrt{61}}.
\tag{9}
\]

Since `61*16^2=15616<15625=125^2`, one has `sqrt(61)<125/16`.
Thus the right side of (9) is strictly larger than

\[
\frac{16\sqrt6}{25}+\frac{48}{125}>
\frac{39}{20}.
\]

For the last comparison, multiplication by `500` reduces it to
`320sqrt(6)>783`, whose squared comparison is
`614400>613089`. This contradicts (8). We have proved

\[
1\le c<\frac65,\qquad
y=\sqrt{1+c^2}<\frac85.
\tag{10}
\]

## 4. The same small row value forces `z<8/5`

The function `f(c)=1/sqrt(1+c^2)` is convex for `c>=1`, because

\[
f''(c)=\frac{2c^2-1}{(1+c^2)^{5/2}}>0.
\]

Its tangent at one therefore gives

\[
\frac1{\sqrt{1+c^2}}\ge\frac{3-c}{2\sqrt2}.
\tag{11}
\]

Suppose `z>=8/5` and write `d=sqrt(1+z^2)`. Then

\[
\frac1z-\frac d{2\sqrt2}<0.
\]

Indeed `z^2d^2>=5696/625>8`. Using (10)--(11) and the negative sign
of this coefficient gives

\[
\begin{aligned}
L&\ge\frac{3d}{2\sqrt2}
   +c\left(\frac1z-\frac d{2\sqrt2}\right)\\
 &\ge\frac6{5z}+\frac{9d}{10\sqrt2}=:G(z).
\end{aligned}
\tag{12}
\]

The function `G` increases strictly on `z>=8/5`. On that interval,
`1/z^2<=25/64`, `z/sqrt(1+z^2)>=4/5`, and `1/sqrt(2)>2/3`, so

\[
G'(z)
=-\frac6{5z^2}+\frac{9z}{10\sqrt2\sqrt{1+z^2}}
>-\frac{15}{32}+\frac{12}{25}
=\frac9{800}>0.
\]

At the endpoint,

\[
G(8/5)=\frac34+\frac{9\sqrt{178}}{100}>
\frac{39}{20},
\]

since `9*178=1602>1600=40^2`. This contradicts (8), proving

\[
0<z<\frac85,\qquad
d=\sqrt{1+z^2}<\frac{\sqrt{89}}5<\frac{19}{10}.
\tag{13}
\]

## 5. Minimizing the reciprocal sum in `b`

Keep `c,z,d` fixed and write

\[
A=1+c+d>3,\qquad
B=\frac1y+\frac1z>\frac54,
\]

where the last bound follows from (10) and (13). Define

\[
\mathcal R(b)=(A+b)\left(B+\frac1{\sqrt{1+b^2}}\right).
\]

Direct differentiation gives

\[
\mathcal R'(b)=B+\frac{1-Ab}{(1+b^2)^{3/2}},
\qquad
\mathcal R''(b)=\frac{2Ab^2-A-3b}{(1+b^2)^{5/2}}.
\tag{14}
\]

For `b>=1` the numerator of the second derivative is nonnegative:

\[
2Ab^2-A-3b
\ge3(2b^2-b-1)=3(2b+1)(b-1)\ge0.
\]

Moreover `c+d<31/10` and `sqrt(2)>7/5` imply

\[
\mathcal R'(1)
=B-\frac{c+d}{2\sqrt2}
>\frac54-\frac{31}{28}=\frac17>0.
\]

Hence `mathcal R` is strictly increasing throughout `b>=1`.

## 6. The two boundary reductions

### Case 1: `z<=y`

By Section 5, the original reciprocal sum is at least

\[
\mathcal R(1)
=(2+c+\sqrt{1+z^2})
  \left(\frac1{\sqrt2}+\frac1y+\frac1z\right).
\]

At fixed `c`, this expression decreases with `z` on `0<z<=y`.
To check this, set `C_0=1/sqrt(2)+1/y`. Its derivative, multiplied by
the positive number `z^2sqrt(1+z^2)`, has numerator

\[
C_0z^3-(2+c)\sqrt{1+z^2}-1.
\tag{15}
\]

Since `z<=y<8/5` and `sqrt(2)>7/5`,

\[
C_0z^2\le\frac{y^2}{\sqrt2}+y
<\frac{64}{35}+\frac85=\frac{24}{7}
<\frac{29}{8}
<2+c+\frac1z.
\]

Multiplying by `z` and using `sqrt(1+z^2)>z` shows that (15) is
negative. Therefore

\[
R\ge\mathcal R(1)
\ge(2+c+\sqrt{2+c^2})
     \left(\frac1{\sqrt2}+\frac2{\sqrt{1+c^2}}\right)>10.
\]

The final strict inequality is the pure-star lemma, with leaves
`1,1,c`; its hypothesis holds because `1+c^2=y^2<64/25`.
This contradicts (2).

### Case 2: `z>y`

Put

\[
b_0=\sqrt{z^2-c^2}>1.
\]

Condition (1) gives `b>=b_0`, so Section 5 yields
`R>=mathcal R(b_0)`. But

\[
b_0^2+c^2=z^2<\frac{64}{25},\qquad
d=\sqrt{1+b_0^2+c^2}.
\]

Thus `mathcal R(b_0)` is precisely the pure-star expression (4), with
leaves `1,b_0,c`. The lemma again gives `R>10`, contradicting (2).

Both cases contradict the assumption (8). Consequently (3) holds. ∎
