# A constructive analytic proof of the supporting-plane inequality

Research proof draft, 2026-12-12. The deficit norm theorem proved in unrestricted_hand_proof.md supplies the only geometric inequality used in the dual-vector construction. All cases of the minimum enclosing ball, including the classical circumcenter case, are proved below by explicit analytic arguments.

Put K=2sqrt(2). Let H_i be the altitude from V_i to the supporting plane of its opposite facet. For P in the tetrahedron, let h_i(P) be the distance to that supporting plane; it is affine on the tetrahedron and equals lambda_i(P) H_i.

## 1. The proved norm lemma

Let w_1,w_2,w_3 be planar unit vectors with a positive relation

    beta_1 w_1 + beta_2 w_2 + beta_3 w_3 = 0.

Set T_i=beta_j/beta_k+beta_k/beta_j, with {i,j,k}={1,2,3}. Given 0<s_i<=1 and arbitrary signs epsilon_i in {-1,1}, put

    n_i=(s_i w_i, epsilon_i sqrt(1-s_i^2)),
    delta_i=(K-T_i/s_i)_+.

The deficit norm theorem gives

    ||sum_i delta_i n_i|| <= 1.                         (L)

It is enough to prove this when every epsilon_i=+1: the horizontal sum is unchanged and the absolute value of the vertical sum can only decrease when signs are changed. Thus the signed version follows immediately from the proved deficit norm theorem. Zero vertical components cause no problem.

## 2. An affine triangle identity, including obtuse triangles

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

## 3. One-vector repair from the norm lemma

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

## 4. Minimum-enclosing-ball face selection

Every nondegenerate tetrahedron has a minimum enclosing ball. Choose a minimal set of its boundary vertices whose convex hull contains the ball center. Such a set has size 2,3, or 4: the center lies in the convex hull of the active vertices by the usual separating-direction argument, and minimality gives relative interior membership. Similarity normalizes its radius to 1 and center to zero.

### 4.1 Four supporting vertices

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

### 4.2 Three supporting vertices

Let A_1,A_2,A_3 be the supporting base, and D the remaining vertex. Their planar circumcenter is zero, their circumradius is 1, and zero lies inside the base. Put S=A_1+A_2+A_3. Then

    |S|<=1.                                            (4)

For an elementary proof, apply the planar projection fact from Section 4.1 in every unit direction e: since zero is strictly inside the supporting base, a small point -t e also belongs to it. Thus e dot S<1 for every e, and in particular |S|<1 by choosing e parallel to S (the case S=0 is immediate). This proves (4) with a strict gap for minimal three-point support.

Write D=d+z nu, where d is horizontal, nu is a unit normal, and z=H_D>0 after orientation. Since |D|<=1,

    d dot S+Kz <=sqrt(|S|^2+K^2) sqrt(|d|^2+z^2)<=3.

The apex margin (3) is 3-d dot S-Kz, so it is nonnegative (strict for a minimal three-point support).

### 4.3 Two supporting vertices: the new selection inequality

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

## 5. Unrestricted strict conclusion

Since (L) is now proved analytically, every nondegenerate tetrahedron satisfies the supporting-plane Kazarinoff inequality for every point in it. The four-support case has a self-contained proof in Section 4.1; Sections 2-4 cover two- and three-point support. No result from an interval verifier is used.

The proof above establishes the nonstrict inequality. For strictness, equality in the three fixed base Cauchy bounds forces P=Q, since the three base vertices are noncollinear. For two-point support with t>0, Q is outside the base, hence outside the tetrahedron, so equality is impossible. In every other repair case Q belongs to the base plane and the apex has nonzero height. The equality classification in the proved deficit norm theorem says that the repair norm is strictly less than one with three active deficits, whereas a unit-norm equality with at most two active deficits makes the active normals horizontal. Thus either ||u_D||<1, or u_D is horizontal and cannot be parallel to Q-D. The apex Cauchy inequality is strict in both cases. This gives R>KH everywhere without invoking a separate edge theorem.

For a minimal three-point support the repair norm is in fact always strictly below one: a two-deficit norm equality would require beta proportional to (sqrt(2),1,1), making the supporting base right-isosceles, whereas its circumcenter is strictly inside its triangle.

This proves the strict supporting-plane theorem for every point in the closed tetrahedron. Numerical searches helped discover the construction; the proof uses only the identities and inequalities displayed here and the fully proved deficit norm theorem.
