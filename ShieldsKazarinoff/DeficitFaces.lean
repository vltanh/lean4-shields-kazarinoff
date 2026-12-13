import ShieldsKazarinoff.DeficitInterior
import ShieldsKazarinoff.DeficitPolynomial
import ShieldsKazarinoff.DeficitPair
import ShieldsKazarinoff.DeficitLower
import ShieldsKazarinoff.DeficitOneUpper
import ShieldsKazarinoff.DeficitTwoUpper

/-!
# Analytic bounds on all box faces

The scalar analytic certificates are connected to the concrete box in
`DeficitLower`, `DeficitOneUpper`, and `DeficitTwoUpper`. Every face bound has
an explicit proof script. This is an uncompiled draft.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff
namespace DeficitFaces

/-- Normalize the two nonzero face coefficients
to `exp(v), exp(-v)` (equivalently use their positive geometric mean), put
`q=(b+b⁻¹)/2` and `w=(b-b⁻¹)/2`, and split at `t=1` and `t=21/16`.
The middle interval uses `DeficitPolynomial.comparison_quotient_lt_one`;
the pair vertex uses `DeficitPair.pair_vertex_le_one`. -/
theorem lower_face_le_one (d : DeficitData)
    (ha : ∀ i, 0 < triCap d.beta i) (x : Triple)
    (hx : InDeficitBox d.beta x) (hz : ∃ i, x i = 0) :
    boxValue d.beta x ≤ 1 := by
  exact DeficitLower.lower_face_le_one d ha x hx hz

/-- The two free-coordinate first and
second variations give `DeficitCritical.two_free_quadratic_le`. Normalize the
other coefficients to `b ≥ 1` and `1`, apply AM-GM to the remaining scale,
and use the three rational ranges in Part III of the manuscript. -/
theorem one_upper_lt_one (d : DeficitData)
    (ha : ∀ i, 0 < triCap d.beta i) (x : Triple)
    (hx : InDeficitBox d.beta x)
    (hmax : ∀ y, InDeficitBox d.beta y → boxValue d.beta y ≤ boxValue d.beta x)
    (hλ : 1 < boxLambda d.beta) (hxpos : ∀ i, 0 < x i)
    (i : Fin 3) (hi : x i = triCap d.beta i)
    (hfree : ∀ j, j ≠ i → x j < triCap d.beta j) :
    boxValue d.beta x < 1 := by
  exact DeficitOneUpper.one_upper_lt_one d ha x hx hmax hλ hxpos i hi hfree

/-- The weighted first variation and the bound on the box parameter force
`3/2<t<21/10` after geometric-mean normalization. The resulting expression
is bounded by `two_upper_normalized_bound`. -/
theorem two_upper_lt_one (d : DeficitData)
    (ha : ∀ i, 0 < triCap d.beta i) (x : Triple)
    (hx : InDeficitBox d.beta x)
    (hmax : ∀ y, InDeficitBox d.beta y → boxValue d.beta y ≤ boxValue d.beta x)
    (hλ : 1 < boxLambda d.beta) (hxpos : ∀ i, 0 < x i)
    (i : Fin 3) (hi : x i < triCap d.beta i)
    (hupper : ∀ j, j ≠ i → x j = triCap d.beta j) :
    boxValue d.beta x < 1 := by
  exact DeficitTwoUpper.two_upper_lt_one d ha x hx hmax hλ hxpos i hi hupper

end DeficitFaces
end ShieldsKazarinoff
