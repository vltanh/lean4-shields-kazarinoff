import Mathlib

/-!
# Exact enclosing-triangle determinant polynomial certificate

This module drafts the purely algebraic certificate in sections 7–9 of
`research/global_geometric_closure.md`. The determinant numerator is defined
from its invariant formula, not from its positive expansion. Both cone
identities are proved by `ring`; positivity then follows from explicitly
printed nonnegative polynomials and two expansions of the boundary factor.

This is only the polynomial component of the enclosing-triangle argument.
The matrix interpretation, star inequality, and geometric transfer remain
in the accompanying hand proof and are not asserted by this module.

All source is uncompiled. The scripts use ordinary `ring` and `positivity`
tactics; no external checker or numerical oracle is a proof premise.
No Lean compiler or build was run.
-/

noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ShieldsKazarinoff.EnclosingTrianglePolynomial

/-- Invariant numerator `P` of the determinant, with the active deficit
numerators supplied as ordinary polynomial expressions. -/
def determinantNumerator (a b c l₁ l₂ l₃ : ℝ) : ℝ :=
  let L := 2 * a * b * c
  let J := 2 * a ^ 2 * b ^ 2 + 2 * a ^ 2 * c ^ 2 + 2 * b ^ 2 * c ^ 2 -
    a ^ 4 - b ^ 4 - c ^ 4
  let R := a ^ 2 * l₁ ^ 2 + b ^ 2 * l₂ ^ 2 + c ^ 2 * l₃ ^ 2
  let Z₀ := 3 * L ^ 2 - 4 * R
  let V := R + l₁ * l₂ * (c ^ 2 - a ^ 2 - b ^ 2) +
    l₁ * l₃ * (b ^ 2 - a ^ 2 - c ^ 2) +
    l₂ * l₃ * (a ^ 2 - b ^ 2 - c ^ 2)
  let T₁ := a ^ 2 * l₁ +
    (l₂ * (c ^ 2 - a ^ 2 - b ^ 2) + l₃ * (b ^ 2 - a ^ 2 - c ^ 2)) / 2
  let T₂ := b ^ 2 * l₂ +
    (l₁ * (c ^ 2 - a ^ 2 - b ^ 2) + l₃ * (a ^ 2 - b ^ 2 - c ^ 2)) / 2
  let T₃ := c ^ 2 * l₃ +
    (l₁ * (b ^ 2 - a ^ 2 - c ^ 2) + l₂ * (a ^ 2 - b ^ 2 - c ^ 2)) / 2
  let W := l₁ ^ 2 * T₁ ^ 2 + l₂ ^ 2 * T₂ ^ 2 + l₃ ^ 2 * T₃ ^ 2
  let B := J / 4 * (l₁ ^ 2 * l₂ ^ 2 + l₁ ^ 2 * l₃ ^ 2 + l₂ ^ 2 * l₃ ^ 2)
  Z₀ * (256 * B + 16 * Z₀ * R + Z₀ ^ 2) -
    48 * L ^ 2 * ((16 * R + Z₀) * V - 16 * W)

/-- Three active deficits, for ordered balancing coefficients with `c ≤ 2a`. -/
def threeDeficitPolynomial (a b c : ℝ) : ℝ :=
  determinantNumerator a b c
    (5 * b * c - 2 * b ^ 2 - 2 * c ^ 2)
    (5 * a * c - 2 * a ^ 2 - 2 * c ^ 2)
    (5 * a * b - 2 * a ^ 2 - 2 * b ^ 2)

/-- Two active deficits: the middle coefficient has zero deficit. -/
def twoDeficitPolynomial (a b c : ℝ) : ℝ :=
  determinantNumerator a b c
    (5 * b * c - 2 * b ^ 2 - 2 * c ^ 2) 0
    (5 * a * b - 2 * a ^ 2 - 2 * b ^ 2)

/-- The common binary boundary factor. -/
def boundaryFactor (x y : ℝ) : ℝ :=
  1152 * x ^ 14 +
  7680 * x ^ 13 * y +
  15408 * x ^ 12 * y ^ 2 +
  (-8652) * x ^ 11 * y ^ 3 +
  (-75808) * x ^ 10 * y ^ 4 +
  (-66292) * x ^ 9 * y ^ 5 +
  176324 * x ^ 8 * y ^ 6 +
  546849 * x ^ 7 * y ^ 7 +
  717572 * x ^ 6 * y ^ 8 +
  566147 * x ^ 5 * y ^ 9 +
  290714 * x ^ 4 * y ^ 10 +
  98358 * x ^ 3 * y ^ 11 +
  21204 * x ^ 2 * y ^ 12 +
  2640 * x * y ^ 13 +
  144 * y ^ 14

private def leftExpansion (x y : ℝ) : ℝ :=
  1152 * x ^ 14 +
  23808 * x ^ 13 * y +
  220080 * x ^ 12 * y ^ 2 +
  1194612 * x ^ 11 * y ^ 3 +
  4195580 * x ^ 10 * y ^ 4 +
  9887032 * x ^ 9 * y ^ 5 +
  15711332 * x ^ 8 * y ^ 6 +
  16954489 * x ^ 7 * y ^ 7 +
  14872483 * x ^ 6 * y ^ 8 +
  19169520 * x ^ 5 * y ^ 9 +
  32511104 * x ^ 4 * y ^ 10 +
  40200483 * x ^ 3 * y ^ 11 +
  30353581 * x ^ 2 * y ^ 12 +
  12728664 * x * y ^ 13 +
  2293440 * y ^ 14

private def rightExpansion (x y : ℝ) : ℝ :=
  2293440 * x ^ 14 +
  19379496 * x ^ 13 * y +
  73583989 * x ^ 12 * y ^ 2 +
  166018857 * x ^ 11 * y ^ 3 +
  248977673 * x ^ 10 * y ^ 4 +
  263174895 * x ^ 9 * y ^ 5 +
  202699135 * x ^ 8 * y ^ 6 +
  115830553 * x ^ 7 * y ^ 7 +
  49450187 * x ^ 6 * y ^ 8 +
  15723745 * x ^ 5 * y ^ 9 +
  3671300 * x ^ 4 * y ^ 10 +
  611142 * x ^ 3 * y ^ 11 +
  68628 * x ^ 2 * y ^ 12 +
  4656 * x * y ^ 13 +
  144 * y ^ 14

lemma boundary_left_identity (x y : ℝ) :
    boundaryFactor (x + y) y = leftExpansion x y := by
  dsimp [boundaryFactor, leftExpansion]
  ring

lemma boundary_right_identity (x y : ℝ) :
    boundaryFactor x (x + y) = rightExpansion x y := by
  dsimp [boundaryFactor, rightExpansion]
  ring

private lemma leftExpansion_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ leftExpansion x y := by
  dsimp [leftExpansion]
  positivity

private lemma rightExpansion_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ rightExpansion x y := by
  dsimp [rightExpansion]
  positivity

/-- The binary factor is nonnegative on the whole nonnegative quadrant. -/
theorem boundaryFactor_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ boundaryFactor x y := by
  by_cases hxy : x ≤ y
  · have hd : 0 ≤ y - x := sub_nonneg.mpr hxy
    have h := rightExpansion_nonneg x (y - x) hx hd
    rw [← boundary_right_identity] at h
    have heq : x + (y - x) = y := by ring
    simpa only [heq] using h
  · have hyx : y ≤ x := le_of_lt (not_le.mp hxy)
    have hd : 0 ≤ x - y := sub_nonneg.mpr hyx
    have h := leftExpansion_nonneg (x - y) y hd hy
    rw [← boundary_left_identity] at h
    have heq : (x - y) + y = x := by ring
    simpa only [heq] using h

private def r3Row0 (x y : ℝ) : ℝ :=
  8 * (
  2304 * x ^ 17 +
  40512 * x ^ 16 * y +
  279000 * x ^ 15 * y ^ 2 +
  1065072 * x ^ 14 * y ^ 3 +
  2648802 * x ^ 13 * y ^ 4 +
  4959382 * x ^ 12 * y ^ 5 +
  8269213 * x ^ 11 * y ^ 6 +
  13375456 * x ^ 10 * y ^ 7 +
  19347901 * x ^ 9 * y ^ 8 +
  22306610 * x ^ 8 * y ^ 9 +
  19306301 * x ^ 7 * y ^ 10 +
  12257168 * x ^ 6 * y ^ 11 +
  5630309 * x ^ 5 * y ^ 12 +
  1835076 * x ^ 4 * y ^ 13 +
  409314 * x ^ 3 * y ^ 14 +
  58356 * x ^ 2 * y ^ 15 +
  4632 * x * y ^ 16 +
  144 * y ^ 17)

private lemma r3Row0_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r3Row0 x y := by
  dsimp [r3Row0]
  positivity

private def r3Row1 (x y : ℝ) : ℝ :=
  2 * (
  83712 * x ^ 16 +
  1279392 * x ^ 15 * y +
  8327760 * x ^ 14 * y ^ 2 +
  31649824 * x ^ 13 * y ^ 3 +
  81549441 * x ^ 12 * y ^ 4 +
  158595872 * x ^ 11 * y ^ 5 +
  252411994 * x ^ 10 * y ^ 6 +
  339677368 * x ^ 9 * y ^ 7 +
  378452975 * x ^ 8 * y ^ 8 +
  334240504 * x ^ 7 * y ^ 9 +
  225291664 * x ^ 6 * y ^ 10 +
  112670924 * x ^ 5 * y ^ 11 +
  40711806 * x ^ 4 * y ^ 12 +
  10252828 * x ^ 3 * y ^ 13 +
  1693680 * x ^ 2 * y ^ 14 +
  163104 * x * y ^ 15 +
  6816 * y ^ 16)

private lemma r3Row1_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r3Row1 x y := by
  dsimp [r3Row1]
  positivity

private def r3Row2 (x y : ℝ) : ℝ :=
  2 * (
  406464 * x ^ 15 +
  5599104 * x ^ 14 * y +
  33787184 * x ^ 13 * y ^ 2 +
  121446212 * x ^ 12 * y ^ 3 +
  299481565 * x ^ 11 * y ^ 4 +
  553835834 * x ^ 10 * y ^ 5 +
  810392304 * x ^ 9 * y ^ 6 +
  953604076 * x ^ 8 * y ^ 7 +
  889964483 * x ^ 7 * y ^ 8 +
  641151438 * x ^ 6 * y ^ 9 +
  346531282 * x ^ 5 * y ^ 10 +
  136468892 * x ^ 4 * y ^ 11 +
  37742206 * x ^ 3 * y ^ 12 +
  6913300 * x ^ 2 * y ^ 13 +
  749592 * x * y ^ 14 +
  36192 * y ^ 15)

private lemma r3Row2_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r3Row2 x y := by
  dsimp [r3Row2]
  positivity

private def r3Row3 (x y : ℝ) : ℝ :=
  1 * (
  2550624 * x ^ 14 +
  31484368 * x ^ 13 * y +
  173466638 * x ^ 12 * y ^ 2 +
  577421074 * x ^ 11 * y ^ 3 +
  1328074677 * x ^ 10 * y ^ 4 +
  2276482681 * x ^ 9 * y ^ 5 +
  3017934797 * x ^ 8 * y ^ 6 +
  3112263202 * x ^ 7 * y ^ 7 +
  2460858845 * x ^ 6 * y ^ 8 +
  1456968043 * x ^ 5 * y ^ 9 +
  627707277 * x ^ 4 * y ^ 10 +
  189635140 * x ^ 3 * y ^ 11 +
  37919126 * x ^ 2 * y ^ 12 +
  4497112 * x * y ^ 13 +
  239076 * y ^ 14)

private lemma r3Row3_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r3Row3 x y := by
  dsimp [r3Row3]
  positivity

private def r3Row4 (x y : ℝ) : ℝ :=
  2 * (
  2726000 * x ^ 13 +
  30171070 * x ^ 12 * y +
  151128541 * x ^ 11 * y ^ 2 +
  462203837 * x ^ 10 * y ^ 3 +
  980054563 * x ^ 9 * y ^ 4 +
  1535421587 * x ^ 8 * y ^ 5 +
  1820772154 * x ^ 7 * y ^ 6 +
  1630251890 * x ^ 6 * y ^ 7 +
  1082670124 * x ^ 5 * y ^ 8 +
  519229670 * x ^ 4 * y ^ 9 +
  173289655 * x ^ 3 * y ^ 10 +
  37983932 * x ^ 2 * y ^ 11 +
  4903307 * x * y ^ 12 +
  282358 * y ^ 13)

private lemma r3Row4_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r3Row4 x y := by
  dsimp [r3Row4]
  positivity

private def r3Row5 (x y : ℝ) : ℝ :=
  2 * (
  4150690 * x ^ 12 +
  41260655 * x ^ 11 * y +
  187519430 * x ^ 10 * y ^ 2 +
  524010310 * x ^ 9 * y ^ 3 +
  1014433491 * x ^ 8 * y ^ 4 +
  1433054248 * x ^ 7 * y ^ 5 +
  1496563954 * x ^ 6 * y ^ 6 +
  1143630628 * x ^ 5 * y ^ 7 +
  624344844 * x ^ 4 * y ^ 8 +
  234760948 * x ^ 3 * y ^ 9 +
  57350282 * x ^ 2 * y ^ 10 +
  8156210 * x * y ^ 11 +
  511330 * y ^ 12)

private lemma r3Row5_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r3Row5 x y := by
  dsimp [r3Row5]
  positivity

private def r3Row6 (x y : ℝ) : ℝ :=
  2 * (
  4673290 * x ^ 11 +
  41660701 * x ^ 10 * y +
  171042157 * x ^ 9 * y ^ 2 +
  433410365 * x ^ 8 * y ^ 3 +
  756982888 * x ^ 7 * y ^ 4 +
  948622442 * x ^ 6 * y ^ 5 +
  854835646 * x ^ 5 * y ^ 6 +
  543373634 * x ^ 4 * y ^ 7 +
  235189165 * x ^ 3 * y ^ 8 +
  65383103 * x ^ 2 * y ^ 9 +
  10453619 * x * y ^ 10 +
  726890 * y ^ 11)

private lemma r3Row6_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r3Row6 x y := by
  dsimp [r3Row6]
  positivity

private def r3Row7 (x y : ℝ) : ℝ :=
  1 * (
  7978803 * x ^ 10 +
  63415803 * x ^ 9 * y +
  233338459 * x ^ 8 * y ^ 2 +
  530361868 * x ^ 7 * y ^ 3 +
  823120877 * x ^ 6 * y ^ 4 +
  896408755 * x ^ 5 * y ^ 5 +
  678234665 * x ^ 4 * y ^ 6 +
  345102934 * x ^ 3 * y ^ 7 +
  111462727 * x ^ 2 * y ^ 8 +
  20463123 * x * y ^ 9 +
  1613931 * y ^ 10)

private lemma r3Row7_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r3Row7 x y := by
  dsimp [r3Row7]
  positivity

private def r3Row8 (x y : ℝ) : ℝ :=
  2 * (
  2613532 * x ^ 9 +
  18334364 * x ^ 8 * y +
  59766809 * x ^ 7 * y ^ 2 +
  120149487 * x ^ 6 * y ^ 3 +
  162572419 * x ^ 5 * y ^ 4 +
  149796539 * x ^ 4 * y ^ 5 +
  91530999 * x ^ 3 * y ^ 6 +
  35053090 * x ^ 2 * y ^ 7 +
  7538587 * x * y ^ 8 +
  688526 * y ^ 9)

private lemma r3Row8_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r3Row8 x y := by
  dsimp [r3Row8]
  positivity

private def r3Row9 (x y : ℝ) : ℝ :=
  2 * (
  1314694 * x ^ 8 +
  8024913 * x ^ 7 * y +
  22834528 * x ^ 6 * y ^ 2 +
  39904982 * x ^ 5 * y ^ 3 +
  45944683 * x ^ 4 * y ^ 4 +
  34504136 * x ^ 3 * y ^ 5 +
  16015144 * x ^ 2 * y ^ 6 +
  4117878 * x * y ^ 7 +
  444022 * y ^ 8)

private lemma r3Row9_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r3Row9 x y := by
  dsimp [r3Row9]
  positivity

private def r3Row10 (x y : ℝ) : ℝ :=
  2 * (
  502934 * x ^ 7 +
  2620651 * x ^ 6 * y +
  6391525 * x ^ 5 * y ^ 2 +
  9506927 * x ^ 4 * y ^ 3 +
  9009205 * x ^ 3 * y ^ 4 +
  5200745 * x ^ 2 * y ^ 5 +
  1637519 * x * y ^ 6 +
  212890 * y ^ 7)

private lemma r3Row10_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r3Row10 x y := by
  dsimp [r3Row10]
  positivity

private def r3Row11 (x y : ℝ) : ℝ :=
  2 * (
  143397 * x ^ 6 +
  621603 * x ^ 5 * y +
  1271110 * x ^ 4 * y ^ 2 +
  1566457 * x ^ 3 * y ^ 3 +
  1160272 * x ^ 2 * y ^ 4 +
  461625 * x * y ^ 5 +
  74367 * y ^ 6)

private lemma r3Row11_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r3Row11 x y := by
  dsimp [r3Row11]
  positivity

private def r3Row12 (x y : ℝ) : ℝ :=
  4 * (
  14724 * x ^ 5 +
  51188 * x ^ 4 * y +
  85515 * x ^ 3 * y ^ 2 +
  84060 * x ^ 2 * y ^ 3 +
  44131 * x * y ^ 4 +
  9174 * y ^ 5)

private lemma r3Row12_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r3Row12 x y := by
  dsimp [r3Row12]
  positivity

private def r3Row13 (x y : ℝ) : ℝ :=
  4 * (
  2054 * x ^ 4 +
  5413 * x ^ 3 * y +
  7197 * x ^ 2 * y ^ 2 +
  5278 * x * y ^ 3 +
  1514 * y ^ 4)

private lemma r3Row13_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r3Row13 x y := by
  dsimp [r3Row13]
  positivity

private def r3Row14 (x y : ℝ) : ℝ :=
  12 * (
  58 * x ^ 3 +
  105 * x ^ 2 * y +
  111 * x * y ^ 2 +
  50 * y ^ 3)

private lemma r3Row14_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r3Row14 x y := by
  dsimp [r3Row14]
  positivity

private def r3Row15 (x y : ℝ) : ℝ :=
  27 * (
  x ^ 2 +
  x * y +
  y ^ 2)

private lemma r3Row15_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r3Row15 x y := by
  dsimp [r3Row15]
  positivity

/-- The nonnegative remainder in the 3-deficit cone identity. -/
def remainder3 (x y z : ℝ) : ℝ :=
  r3Row0 x y +
  r3Row1 x y * z +
  r3Row2 x y * z ^ 2 +
  r3Row3 x y * z ^ 3 +
  r3Row4 x y * z ^ 4 +
  r3Row5 x y * z ^ 5 +
  r3Row6 x y * z ^ 6 +
  r3Row7 x y * z ^ 7 +
  r3Row8 x y * z ^ 8 +
  r3Row9 x y * z ^ 9 +
  r3Row10 x y * z ^ 10 +
  r3Row11 x y * z ^ 11 +
  r3Row12 x y * z ^ 12 +
  r3Row13 x y * z ^ 13 +
  r3Row14 x y * z ^ 14 +
  r3Row15 x y * z ^ 15

lemma remainder3_nonneg (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) : 0 ≤ remainder3 x y z := by
  have h0 := r3Row0_nonneg x y hx hy
  have h1 := r3Row1_nonneg x y hx hy
  have h2 := r3Row2_nonneg x y hx hy
  have h3 := r3Row3_nonneg x y hx hy
  have h4 := r3Row4_nonneg x y hx hy
  have h5 := r3Row5_nonneg x y hx hy
  have h6 := r3Row6_nonneg x y hx hy
  have h7 := r3Row7_nonneg x y hx hy
  have h8 := r3Row8_nonneg x y hx hy
  have h9 := r3Row9_nonneg x y hx hy
  have h10 := r3Row10_nonneg x y hx hy
  have h11 := r3Row11_nonneg x y hx hy
  have h12 := r3Row12_nonneg x y hx hy
  have h13 := r3Row13_nonneg x y hx hy
  have h14 := r3Row14_nonneg x y hx hy
  have h15 := r3Row15_nonneg x y hx hy
  dsimp [remainder3]
  positivity

private def r2Row0 (x y : ℝ) : ℝ :=
  64 * (
  30144 * x ^ 16 * y +
  280416 * x ^ 15 * y ^ 2 +
  1156488 * x ^ 14 * y ^ 3 +
  2924476 * x ^ 13 * y ^ 4 +
  5764270 * x ^ 12 * y ^ 5 +
  11142574 * x ^ 11 * y ^ 6 +
  21264711 * x ^ 10 * y ^ 7 +
  33923192 * x ^ 9 * y ^ 8 +
  40694881 * x ^ 8 * y ^ 9 +
  35505398 * x ^ 7 * y ^ 10 +
  22305951 * x ^ 6 * y ^ 11 +
  9983436 * x ^ 5 * y ^ 12 +
  3112561 * x ^ 4 * y ^ 13 +
  646008 * x ^ 3 * y ^ 14 +
  81498 * x ^ 2 * y ^ 15 +
  5076 * x * y ^ 16 +
  72 * y ^ 17)

private lemma r2Row0_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r2Row0 x y := by
  dsimp [r2Row0]
  positivity

private def r2Row1 (x y : ℝ) : ℝ :=
  16 * (
  6144 * x ^ 16 +
  1478400 * x ^ 15 * y +
  13664448 * x ^ 14 * y ^ 2 +
  59800800 * x ^ 13 * y ^ 3 +
  169810160 * x ^ 12 * y ^ 4 +
  368441312 * x ^ 11 * y ^ 5 +
  664148381 * x ^ 10 * y ^ 6 +
  996822954 * x ^ 9 * y ^ 7 +
  1193395571 * x ^ 8 * y ^ 8 +
  1091524182 * x ^ 7 * y ^ 9 +
  739884635 * x ^ 6 * y ^ 10 +
  362717114 * x ^ 5 * y ^ 11 +
  124939845 * x ^ 4 * y ^ 12 +
  28897686 * x ^ 3 * y ^ 13 +
  4134240 * x ^ 2 * y ^ 14 +
  308136 * x * y ^ 15 +
  7320 * y ^ 16)

private lemma r2Row1_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r2Row1 x y := by
  dsimp [r2Row1]
  positivity

private def r2Row2 (x y : ℝ) : ℝ :=
  16 * (
  113664 * x ^ 15 +
  11126400 * x ^ 14 * y +
  98142816 * x ^ 13 * y ^ 2 +
  424617696 * x ^ 12 * y ^ 3 +
  1197114112 * x ^ 11 * y ^ 4 +
  2494617580 * x ^ 10 * y ^ 5 +
  4054546744 * x ^ 9 * y ^ 6 +
  5171242890 * x ^ 8 * y ^ 7 +
  5080155803 * x ^ 7 * y ^ 8 +
  3746180653 * x ^ 6 * y ^ 9 +
  2017861760 * x ^ 5 * y ^ 10 +
  768969372 * x ^ 4 * y ^ 11 +
  198072975 * x ^ 3 * y ^ 12 +
  31934221 * x ^ 2 * y ^ 13 +
  2769078 * x * y ^ 14 +
  87180 * y ^ 15)

private lemma r2Row2_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r2Row2 x y := by
  dsimp [r2Row2]
  positivity

private def r2Row3 (x y : ℝ) : ℝ :=
  4 * (
  3932160 * x ^ 14 +
  229277568 * x ^ 13 * y +
  1885994880 * x ^ 12 * y ^ 2 +
  7780957968 * x ^ 11 * y ^ 3 +
  20780310180 * x ^ 10 * y ^ 4 +
  39927215216 * x ^ 9 * y ^ 5 +
  57597320662 * x ^ 8 * y ^ 6 +
  62851035480 * x ^ 7 * y ^ 7 +
  51283200609 * x ^ 6 * y ^ 8 +
  30612408804 * x ^ 5 * y ^ 9 +
  12965575402 * x ^ 4 * y ^ 10 +
  3726340620 * x ^ 3 * y ^ 11 +
  675447333 * x ^ 2 * y ^ 12 +
  67148000 * x * y ^ 13 +
  2585166 * y ^ 14)

private lemma r2Row3_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r2Row3 x y := by
  dsimp [r2Row3]
  positivity

private def r2Row4 (x y : ℝ) : ℝ :=
  4 * (
  21104640 * x ^ 13 +
  857860416 * x ^ 12 * y +
  6481093824 * x ^ 11 * y ^ 2 +
  24912801048 * x ^ 10 * y ^ 3 +
  61353998268 * x ^ 9 * y ^ 4 +
  106189086122 * x ^ 8 * y ^ 5 +
  133950810760 * x ^ 7 * y ^ 6 +
  123970747629 * x ^ 6 * y ^ 7 +
  83226613029 * x ^ 5 * y ^ 8 +
  39522301174 * x ^ 4 * y ^ 9 +
  12736602706 * x ^ 3 * y ^ 10 +
  2598292657 * x ^ 2 * y ^ 11 +
  294105765 * x * y ^ 12 +
  13357578 * y ^ 13)

private lemma r2Row4_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r2Row4 x y := by
  dsimp [r2Row4]
  positivity

private def r2Row5 (x y : ℝ) : ℝ :=
  1 * (
  314701824 * x ^ 12 +
  9668595456 * x ^ 11 * y +
  66289364544 * x ^ 10 * y ^ 2 +
  233167823712 * x ^ 9 * y ^ 3 +
  518875725768 * x ^ 8 * y ^ 4 +
  793486577720 * x ^ 7 * y ^ 5 +
  860319941233 * x ^ 6 * y ^ 6 +
  663543129114 * x ^ 5 * y ^ 7 +
  358184265975 * x ^ 4 * y ^ 8 +
  130553864980 * x ^ 3 * y ^ 9 +
  30106394359 * x ^ 2 * y ^ 10 +
  3874174762 * x * y ^ 11 +
  204064137 * y ^ 12)

private lemma r2Row5_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r2Row5 x y := by
  dsimp [r2Row5]
  positivity

private def r2Row6 (x y : ℝ) : ℝ :=
  2 * (
  431967744 * x ^ 11 +
  10495464000 * x ^ 10 * y +
  64579652448 * x ^ 9 * y ^ 2 +
  204479685888 * x ^ 8 * y ^ 3 +
  403514140140 * x ^ 7 * y ^ 4 +
  534486034486 * x ^ 6 * y ^ 5 +
  487395792713 * x ^ 5 * y ^ 6 +
  304974574899 * x ^ 4 * y ^ 7 +
  127377436010 * x ^ 3 * y ^ 8 +
  33473701816 * x ^ 2 * y ^ 9 +
  4910784921 * x * y ^ 10 +
  297917943 * y ^ 11)

private lemma r2Row6_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r2Row6 x y := by
  dsimp [r2Row6]
  positivity

private def r2Row7 (x y : ℝ) : ℝ :=
  1 * (
  1806411264 * x ^ 10 +
  35608324992 * x ^ 9 * y +
  194335186176 * x ^ 8 * y ^ 2 +
  544654029888 * x ^ 7 * y ^ 3 +
  934199085276 * x ^ 6 * y ^ 4 +
  1047014316800 * x ^ 5 * y ^ 5 +
  779959377235 * x ^ 4 * y ^ 6 +
  380236065300 * x ^ 3 * y ^ 7 +
  115282846306 * x ^ 2 * y ^ 8 +
  19415779892 * x * y ^ 9 +
  1356244731 * y ^ 10)

private lemma r2Row7_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r2Row7 x y := by
  dsimp [r2Row7]
  positivity

private def r2Row8 (x y : ℝ) : ℝ :=
  4 * (
  733480320 * x ^ 9 +
  11884223328 * x ^ 8 * y +
  56753686128 * x ^ 7 * y ^ 2 +
  138142529520 * x ^ 6 * y ^ 3 +
  201121474608 * x ^ 5 * y ^ 4 +
  185045006901 * x ^ 4 * y ^ 5 +
  108001372843 * x ^ 3 * y ^ 6 +
  38446263844 * x ^ 2 * y ^ 7 +
  7518390142 * x * y ^ 8 +
  607733604 * y ^ 9)

private lemma r2Row8_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r2Row8 x y := by
  dsimp [r2Row8]
  positivity

private def r2Row9 (x y : ℝ) : ℝ :=
  1 * (
  3739991424 * x ^ 8 +
  50004050304 * x ^ 7 * y +
  205522993968 * x ^ 6 * y ^ 2 +
  424539210048 * x ^ 5 * y ^ 3 +
  508864882436 * x ^ 4 * y ^ 4 +
  368363109784 * x ^ 3 * y ^ 5 +
  157756238247 * x ^ 2 * y ^ 6 +
  36420466290 * x * y ^ 7 +
  3440904819 * y ^ 8)

private lemma r2Row9_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r2Row9 x y := by
  dsimp [r2Row9]
  positivity

private def r2Row10 (x y : ℝ) : ℝ :=
  2 * (
  1876722624 * x ^ 7 +
  20626142112 * x ^ 6 * y +
  71428329072 * x ^ 5 * y ^ 2 +
  121492513344 * x ^ 4 * y ^ 3 +
  114877370780 * x ^ 3 * y ^ 4 +
  61249168794 * x ^ 2 * y ^ 5 +
  17088723889 * x * y ^ 6 +
  1916448363 * y ^ 7)

private lemma r2Row10_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r2Row10 x y := by
  dsimp [r2Row10]
  positivity

private def r2Row11 (x y : ℝ) : ℝ :=
  1 * (
  2955226944 * x ^ 6 +
  26386627968 * x ^ 5 * y +
  74809479504 * x ^ 4 * y ^ 2 +
  100417062144 * x ^ 3 * y ^ 3 +
  70107184436 * x ^ 2 * y ^ 4 +
  24438002800 * x * y ^ 5 +
  3326926893 * y ^ 6)

private lemma r2Row11_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r2Row11 x y := by
  dsimp [r2Row11]
  positivity

private def r2Row12 (x y : ℝ) : ℝ :=
  12 * (
  150487680 * x ^ 5 +
  1068419056 * x ^ 4 * y +
  2379468352 * x ^ 3 * y ^ 2 +
  2359668264 * x ^ 2 * y ^ 3 +
  1079670864 * x * y ^ 4 +
  184281891 * y ^ 5)

private lemma r2Row12_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r2Row12 x y := by
  dsimp [r2Row12]
  positivity

private def r2Row13 (x y : ℝ) : ℝ :=
  12 * (
  69956240 * x ^ 4 +
  381070880 * x ^ 3 * y +
  624679884 * x ^ 2 * y ^ 2 +
  406288424 * x * y ^ 3 +
  91247063 * y ^ 4)

private lemma r2Row13_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r2Row13 x y := by
  dsimp [r2Row13]
  positivity

private def r2Row14 (x y : ℝ) : ℝ :=
  96 * (
  2989124 * x ^ 3 +
  11758078 * x ^ 2 * y +
  12604247 * x * y ^ 2 +
  4027460 * y ^ 3)

private lemma r2Row14_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r2Row14 x y := by
  dsimp [r2Row14]
  positivity

private def r2Row15 (x y : ℝ) : ℝ :=
  48 * (
  1417028 * x ^ 2 +
  3588688 * x * y +
  1885625 * y ^ 2)

private lemma r2Row15_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r2Row15 x y := by
  dsimp [r2Row15]
  positivity

private def r2Row16 (x y : ℝ) : ℝ :=
  576 * (
  17340 * x +
  21253 * y)

private lemma r2Row16_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r2Row16 x y := by
  dsimp [r2Row16]
  positivity

private def r2Row17 (x y : ℝ) : ℝ :=
  684480 * (
  1)

private lemma r2Row17_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r2Row17 x y := by
  dsimp [r2Row17]
  positivity

/-- The nonnegative remainder in the 2-deficit cone identity. -/
def remainder2 (x y z : ℝ) : ℝ :=
  r2Row0 x z +
  r2Row1 x z * y +
  r2Row2 x z * y ^ 2 +
  r2Row3 x z * y ^ 3 +
  r2Row4 x z * y ^ 4 +
  r2Row5 x z * y ^ 5 +
  r2Row6 x z * y ^ 6 +
  r2Row7 x z * y ^ 7 +
  r2Row8 x z * y ^ 8 +
  r2Row9 x z * y ^ 9 +
  r2Row10 x z * y ^ 10 +
  r2Row11 x z * y ^ 11 +
  r2Row12 x z * y ^ 12 +
  r2Row13 x z * y ^ 13 +
  r2Row14 x z * y ^ 14 +
  r2Row15 x z * y ^ 15 +
  r2Row16 x z * y ^ 16 +
  r2Row17 x z * y ^ 17

lemma remainder2_nonneg (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) : 0 ≤ remainder2 x y z := by
  have h0 := r2Row0_nonneg x z hx hz
  have h1 := r2Row1_nonneg x z hx hz
  have h2 := r2Row2_nonneg x z hx hz
  have h3 := r2Row3_nonneg x z hx hz
  have h4 := r2Row4_nonneg x z hx hz
  have h5 := r2Row5_nonneg x z hx hz
  have h6 := r2Row6_nonneg x z hx hz
  have h7 := r2Row7_nonneg x z hx hz
  have h8 := r2Row8_nonneg x z hx hz
  have h9 := r2Row9_nonneg x z hx hz
  have h10 := r2Row10_nonneg x z hx hz
  have h11 := r2Row11_nonneg x z hx hz
  have h12 := r2Row12_nonneg x z hx hz
  have h13 := r2Row13_nonneg x z hx hz
  have h14 := r2Row14_nonneg x z hx hz
  have h15 := r2Row15_nonneg x z hx hz
  have h16 := r2Row16_nonneg x z hx hz
  have h17 := r2Row17_nonneg x z hx hz
  dsimp [remainder2]
  positivity

/-- Exact degree-eighteen identity in the three-active-deficit cone. -/
theorem threeDeficit_cone_identity (x y z : ℝ) :
    threeDeficitPolynomial (x + y + z) (2 * x + y + z) (2 * x + 2 * y + z) =
      4096 * x * y * (x + y) ^ 2 * boundaryFactor x y +
        512 * z * remainder3 x y z := by
  dsimp [threeDeficitPolynomial, determinantNumerator, boundaryFactor,
    remainder3, r3Row0, r3Row1, r3Row2, r3Row3, r3Row4, r3Row5, r3Row6, r3Row7, r3Row8, r3Row9, r3Row10, r3Row11, r3Row12, r3Row13, r3Row14, r3Row15]
  ring

/-- Exact degree-eighteen identity in the two-active-deficit cone. -/
theorem twoDeficit_cone_identity (x y z : ℝ) :
    twoDeficitPolynomial (x + y + z) (2 * x + 2 * y + z) (2 * x + 3 * y + 2 * z) =
      4096 * x * z * (x + z) ^ 2 * boundaryFactor x z +
        64 * y * remainder2 x y z := by
  dsimp [twoDeficitPolynomial, determinantNumerator, boundaryFactor,
    remainder2, r2Row0, r2Row1, r2Row2, r2Row3, r2Row4, r2Row5, r2Row6, r2Row7, r2Row8, r2Row9, r2Row10, r2Row11, r2Row12, r2Row13, r2Row14, r2Row15, r2Row16, r2Row17]
  ring

lemma threeDeficit_cone_nonneg (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) :
    0 ≤ threeDeficitPolynomial (x + y + z) (2 * x + y + z) (2 * x + 2 * y + z) := by
  rw [threeDeficit_cone_identity]
  have hK := boundaryFactor_nonneg x y hx hy
  have hR := remainder3_nonneg x y z hx hy hz
  positivity

lemma twoDeficit_cone_nonneg (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) :
    0 ≤ twoDeficitPolynomial (x + y + z) (2 * x + 2 * y + z)
      (2 * x + 3 * y + 2 * z) := by
  rw [twoDeficit_cone_identity]
  have hK := boundaryFactor_nonneg x z hx hz
  have hR := remainder2_nonneg x y z hx hy hz
  positivity

/-- The determinant numerator is nonnegative throughout the ordered
three-deficit region. No geometric conclusion is assumed. -/
theorem threeDeficitPolynomial_nonneg (a b c : ℝ) (hab : a ≤ b)
    (hbc : b ≤ c) (hca : c ≤ 2 * a) :
    0 ≤ threeDeficitPolynomial a b c := by
  let x := b - a
  let y := c - b
  let z := 2 * a - c
  have hx : 0 ≤ x := sub_nonneg.mpr hab
  have hy : 0 ≤ y := sub_nonneg.mpr hbc
  have hz : 0 ≤ z := sub_nonneg.mpr hca
  have h := threeDeficit_cone_nonneg x y z hx hy hz
  have ha : x + y + z = a := by dsimp [x, y, z]; ring
  have hb : 2 * x + y + z = b := by dsimp [x, y, z]; ring
  have hc : 2 * x + 2 * y + z = c := by dsimp [x, y, z]; ring
  simpa only [ha, hb, hc] using h

/-- The determinant numerator is nonnegative throughout the ordered
two-deficit region. The weak triangle boundary is included. -/
theorem twoDeficitPolynomial_nonneg (a b c : ℝ) (hba : b ≤ 2 * a)
    (hac : 2 * a ≤ c) (htri : c ≤ a + b) :
    0 ≤ twoDeficitPolynomial a b c := by
  let x := a + b - c
  let y := c - 2 * a
  let z := 2 * a - b
  have hx : 0 ≤ x := sub_nonneg.mpr htri
  have hy : 0 ≤ y := sub_nonneg.mpr hac
  have hz : 0 ≤ z := sub_nonneg.mpr hba
  have h := twoDeficit_cone_nonneg x y z hx hy hz
  have ha : x + y + z = a := by dsimp [x, y, z]; ring
  have hb : 2 * x + 2 * y + z = b := by dsimp [x, y, z]; ring
  have hc : 2 * x + 3 * y + 2 * z = c := by dsimp [x, y, z]; ring
  simpa only [ha, hb, hc] using h

/-- Both active-deficit regimes for an ordered positive balancing triangle.
The complementary `2a ≤ b` regime is handled by the elementary one-deficit
argument in the hand proof, not by a geometric assumption in this theorem. -/
theorem ordered_triangle_certificate (a b c : ℝ) (ha : 0 < a)
    (hab : a ≤ b) (hbc : b ≤ c) (hba : b ≤ 2 * a) (htri : c ≤ a + b) :
    (c ≤ 2 * a ∧ 0 ≤ threeDeficitPolynomial a b c) ∨
      (2 * a ≤ c ∧ 0 ≤ twoDeficitPolynomial a b c) := by
  by_cases hc : c ≤ 2 * a
  · exact Or.inl ⟨hc, threeDeficitPolynomial_nonneg a b c hab hbc hc⟩
  · have hc' : 2 * a ≤ c := le_of_lt (not_le.mp hc)
    exact Or.inr ⟨hc', twoDeficitPolynomial_nonneg a b c hba hc' htri⟩

end ShieldsKazarinoff.EnclosingTrianglePolynomial
