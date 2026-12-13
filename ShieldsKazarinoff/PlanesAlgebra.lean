import ShieldsKazarinoff.Common

/-!
# Scalar inequalities in the supporting-plane construction

Uncompiled draft.  These are the two nontrivial scalar estimates in Part VI of
`research/unrestricted_hand_proof.md`.  The two-support calculation is expressed
using a unit pair `(x,y)` instead of trigonometric coordinates.  Thus it includes
both choices of the vertical sign and does not need any inverse trigonometry.
-/

noncomputable section
open scoped RealInnerProductSpace

namespace ShieldsKazarinoff

lemma kappa_lt_three : kappa < 3 := by
  nlinarith [kappa_sq, kappa_pos]

/-- The two-dimensional Cauchy inequality, with its determinant remainder. -/
lemma two_dot_sq_le (a b c d : ℝ) :
    (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * d - b * c)]

lemma le_of_sq_le_sq_right {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) :
    x ≤ y := by
  nlinarith [sq_nonneg (x + y)]

/-- A version of Cauchy with the two squared radii supplied explicitly. -/
lemma two_dot_le_of_sq {a b c d R S : ℝ}
    (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hab : a ^ 2 + b ^ 2 ≤ R ^ 2)
    (hcd : c ^ 2 + d ^ 2 ≤ S ^ 2) :
    a * c + b * d ≤ R * S := by
  apply le_of_sq_le_sq_right (mul_nonneg hR hS)
  calc
    (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) :=
      two_dot_sq_le a b c d
    _ ≤ R ^ 2 * S ^ 2 :=
      mul_le_mul hab hcd (by positivity) (by positivity)
    _ = (R * S) ^ 2 := by ring

/-- The last scalar step in the circumcenter-inside case. -/
theorem circumcenter_scalar {a h : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hh : 0 ≤ h) (hh' : h ≤ 1) :
    2 * kappa * (a + h) ≤
      6 + 6 * a * h - 2 * Real.sqrt ((1 - a ^ 2) * (1 - h ^ 2)) := by
  let r := Real.sqrt ((1 - a ^ 2) * (1 - h ^ 2))
  have hprod : 0 ≤ (1 - a ^ 2) * (1 - h ^ 2) := by
    apply mul_nonneg <;> nlinarith
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = (1 - a ^ 2) * (1 - h ^ 2) := Real.sq_sqrt hprod
  have hcircle : (a + h) ^ 2 + r ^ 2 = (1 + a * h) ^ 2 := by
    rw [hr2]
    ring
  have hA : 0 ≤ 1 + a * h := by positivity
  have hbound := two_dot_le_of_sq (a := kappa) (b := 1)
    (c := a + h) (d := r) (R := 3) (S := 1 + a * h)
    (by norm_num) hA (by nlinarith [kappa_sq]) hcircle.le
  dsimp [r] at hbound
  linarith

/-- The root comparison in the two-support calculation.  The hypothesis
`c²+p²+2pt=1` is precisely the circumcircle equation for the chosen base. -/
theorem two_support_root_bound {c p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t)
    (hc : c ^ 2 + p ^ 2 + 2 * p * t = 1) :
    Real.sqrt (1 + t ^ 2) *
        Real.sqrt (c ^ 2 + ((p + 3 * t) ^ 2 + 8 * (1 + t ^ 2))) ≤
      3 - p * t + Real.sqrt ((p + 3 * t) ^ 2 + 8 * (1 + t ^ 2)) * t := by
  let ρ := Real.sqrt (1 + t ^ 2)
  let B := Real.sqrt ((p + 3 * t) ^ 2 + 8 * (1 + t ^ 2))
  let M := Real.sqrt (c ^ 2 + ((p + 3 * t) ^ 2 + 8 * (1 + t ^ 2)))
  let A := 3 - p * t
  change ρ * M ≤ A + B * t
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hρ2 : ρ ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hB2 : B ^ 2 = p ^ 2 + 6 * p * t + 17 * t ^ 2 + 8 := by
    dsimp [B]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hM2 : M ^ 2 = c ^ 2 + B ^ 2 := by
    dsimp [M, B]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hpt : p * t ≤ 1 / 2 := by nlinarith [sq_nonneg c, sq_nonneg p]
  have hp2 : p ^ 2 + 2 * p * t ≤ 1 := by nlinarith [sq_nonneg c]
  have hA : 5 / 2 ≤ A := by dsimp [A]; linarith
  have hright : 0 ≤ A + B * t := by nlinarith [mul_nonneg hB ht]
  apply le_of_sq_le_sq_right hright
  by_cases ht0 : t = 0
  · subst t
    rw [mul_pow, hρ2]
    dsimp [A]
    nlinarith
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hminor : 4 * (5 * p + 9 * t) ^ 2 - 25 * B ^ 2 < 0 := by
      nlinarith [sq_nonneg t]
    have hlinear : 5 * p + 9 * t < (5 / 2) * B := by
      have hleft : 0 < 5 * p + 9 * t := by positivity
      nlinarith [sq_nonneg ((5 / 2) * B + (5 * p + 9 * t))]
    have hAB : (5 / 2) * B ≤ A * B := mul_le_mul_of_nonneg_right hA hB
    have hbracket : 0 < A * B - (5 * p + 9 * t - p ^ 2 * t - p * t ^ 2) := by
      nlinarith [mul_nonneg (sq_nonneg p) ht, mul_nonneg hp.le (sq_nonneg t)]
    have hid : (A + B * t) ^ 2 - (ρ * M) ^ 2 =
        2 * t * (A * B - (5 * p + 9 * t - p ^ 2 * t - p * t ^ 2)) := by
      have hc' : c ^ 2 = 1 - p ^ 2 - 2 * p * t := by linarith
      rw [mul_pow, hρ2, hM2, hc', hB2]
      dsimp [A]
      ring
    have hstrict : 0 < (A + B * t) ^ 2 - (ρ * M) ^ 2 := by
      rw [hid]
      positivity
    linarith

/-- Complete scalar selection inequality for a two-point minimum-ball support.

The exchange of the two nonsupporting vertices is encoded by the second circle
inequality.  `x` and `y` are the cosine and sine of their relative angle. -/
theorem two_support_selection {c p t d q x y : ℝ}
    (hp : 0 < p) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (hc : c ^ 2 + p ^ 2 + 2 * p * t = 1)
    (hd : d ^ 2 + q ^ 2 + 2 * q * t ≤ 1)
    (hxy : x ^ 2 + y ^ 2 = 1) :
    kappa * Real.sqrt (1 + t ^ 2) * q * y ≤
      3 - p * t - c * d - (p + 3 * t) * q * x := by
  let ρ := Real.sqrt (1 + t ^ 2)
  let B := Real.sqrt ((p + 3 * t) ^ 2 + 8 * (1 + t ^ 2))
  let M := Real.sqrt (c ^ 2 + ((p + 3 * t) ^ 2 + 8 * (1 + t ^ 2)))
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hρ2 : ρ ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hB2 : B ^ 2 = (p + 3 * t) ^ 2 + 8 * (1 + t ^ 2) :=
    Real.sq_sqrt (by positivity)
  have hM2 : M ^ 2 = c ^ 2 + B ^ 2 := by
    dsimp [M, B]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hfirst : (p + 3 * t) * x + (kappa * ρ) * y ≤ B := by
    have hn : (p + 3 * t) ^ 2 + (kappa * ρ) ^ 2 ≤ B ^ 2 := by
      rw [mul_pow, kappa_sq, hρ2, hB2]
    simpa using two_dot_le_of_sq hB (show (0 : ℝ) ≤ 1 by norm_num) hn hxy.le
  have hsecond : c * d + B * (q + t) ≤ M * ρ := by
    apply two_dot_le_of_sq hM hρ hM2.symm.le
    nlinarith
  have hroot : ρ * M ≤ 3 - p * t + B * t :=
    two_support_root_bound hp ht hc
  have hfirstq := mul_le_mul_of_nonneg_left hfirst hq
  change kappa * ρ * q * y ≤ _
  nlinarith

/-- Three-support apex estimate in raw vector form. -/
theorem three_support_apex {d S : E3} {z : ℝ}
    (hS : ‖S‖ ≤ 1) (hdz : ‖d‖ ^ 2 + z ^ 2 ≤ 1) :
    ⟪d, S⟫_ℝ + kappa * z ≤ 3 := by
  have hinner := real_inner_le_norm d S
  have hS0 := norm_nonneg S
  have hdn := norm_nonneg d
  have hcircle : ‖S‖ ^ 2 + kappa ^ 2 ≤ (3 : ℝ) ^ 2 := by
    nlinarith [kappa_sq]
  have h := two_dot_le_of_sq (a := ‖S‖) (b := kappa)
    (c := ‖d‖) (d := z) (R := 3) (S := 1)
    (by norm_num) (by norm_num) hcircle hdz
  nlinarith

end ShieldsKazarinoff
