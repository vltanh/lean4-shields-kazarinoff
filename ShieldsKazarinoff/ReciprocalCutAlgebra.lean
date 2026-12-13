import Mathlib

/-!
# Algebra for the last reciprocal-cut boundary

Source-only Lean draft: no compilation, elaboration, build, or CI was run.

This file records the sum-of-squares identity and the positive polynomial
certificate in equations (28), (31), and (32) of
`research/reciprocal_cut_boundary.md`. It proves the scalar polynomial
bound `P >= 20` on the stated compact parameter domain.

It does not formalize the minimizing-strata argument, the full reciprocal
singleton-cut theorem, or the unrestricted geometric `5/2` inequality.
There are no admitted goals, custom axioms, or numerical proof premises.
-/

noncomputable section

namespace ShieldsKazarinoff.ReciprocalCutAlgebra

/-! ## The sum-of-squares identity -/

/-- Equation (28), before imposing any sign assumptions. -/
theorem reciprocal_sos_identity (x y v : ℝ) :
    (y + v * x) ^ 2 * (x ^ 2 + y ^ 2) -
        (v ^ 2 + 6 * v + 1) * x ^ 2 * y ^ 2 =
      (y ^ 2 - v * x ^ 2) ^ 2 + 2 * v * x * y * (x - y) ^ 2 := by
  ring

/-- The polynomial inequality furnished by the sum of squares. -/
theorem reciprocal_sos_bound (x y v : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hv : 0 ≤ v) :
    (v ^ 2 + 6 * v + 1) * x ^ 2 * y ^ 2 ≤
      (y + v * x) ^ 2 * (x ^ 2 + y ^ 2) := by
  have hnonneg :
      0 ≤ (y ^ 2 - v * x ^ 2) ^ 2 + 2 * v * x * y * (x - y) ^ 2 := by
    positivity
  have hid := reciprocal_sos_identity x y v
  linarith only [hid, hnonneg]

/-! ## The explicit polynomial certificate -/

/-- The polynomial `P` from equation (30). -/
def boundaryPolynomial (p t : ℝ) : ℝ :=
  4 * p ^ 2 * (p ^ 2 + 4 * p - 4) -
    (3 * p - 2 * t) ^ 2 * ((p + t) ^ 2 - 2 * p + 3)

/-- The coefficient `C` from equation (32). -/
def boundaryCoefficient (p : ℝ) : ℝ :=
  -6 * p ^ 3 + 38 * p ^ 2 + 4 * p - 40

/-- Equation (31), with the substitution `t = (p - 2) / 2 - h`. -/
theorem boundary_polynomial_identity (p h : ℝ) :
    boundaryPolynomial p ((p - 2) / 2 - h) =
      20 + (p - 2) * (3 - p) * (5 * p ^ 2 + 7 * p + 6) +
        h * boundaryCoefficient p +
        h ^ 2 * (12 * p ^ 2 + 12 * p - 36) +
        h ^ 2 * (p - 2 * h) * (8 - p + 2 * h) := by
  dsimp [boundaryPolynomial, boundaryCoefficient]
  ring

/-- Equation (32), expressing `C` using nonnegative terms on `[2,3]`. -/
theorem boundary_coefficient_decomposition (p : ℝ) :
    boundaryCoefficient p =
      6 * p ^ 2 * (3 - p) + 20 * (p ^ 2 - 4) + 4 * (p - 2) + 48 := by
  dsimp [boundaryCoefficient]
  ring

theorem boundary_coefficient_ge_fortyEight (p : ℝ)
    (hp₂ : 2 ≤ p) (hp₃ : p ≤ 3) :
    48 ≤ boundaryCoefficient p := by
  have hleft : 0 ≤ p - 2 := sub_nonneg.mpr hp₂
  have hright : 0 ≤ 3 - p := sub_nonneg.mpr hp₃
  have hpplus : 0 ≤ p + 2 := by linarith
  have hsquare : 0 ≤ p ^ 2 - 4 := by
    have hprod := mul_nonneg hleft hpplus
    nlinarith only [hprod]
  have h₁ : 0 ≤ 6 * p ^ 2 * (3 - p) := by positivity
  have h₂ : 0 ≤ 20 * (p ^ 2 - 4) := by positivity
  have h₃ : 0 ≤ 4 * (p - 2) := by positivity
  rw [boundary_coefficient_decomposition]
  linarith only [h₁, h₂, h₃]

/-- The quantitative polynomial bound in the remaining compact boundary
range. It is an algebraic component of that boundary argument. -/
theorem boundary_polynomial_ge_twenty (p h t : ℝ)
    (hp₂ : 2 ≤ p) (hp₃ : p ≤ 3)
    (hh₀ : 0 ≤ h) (hhp : h ≤ p / 2)
    (ht : t = (p - 2) / 2 - h) :
    20 ≤ boundaryPolynomial p t := by
  have hp₀ : 0 ≤ p := by linarith
  have hleft : 0 ≤ p - 2 := sub_nonneg.mpr hp₂
  have hright : 0 ≤ 3 - p := sub_nonneg.mpr hp₃
  have hpplus : 0 ≤ p + 2 := by linarith
  have hsquare : 4 ≤ p ^ 2 := by
    have hprod := mul_nonneg hleft hpplus
    nlinarith only [hprod]
  have hC : 0 ≤ boundaryCoefficient p := by
    have hstrong := boundary_coefficient_ge_fortyEight p hp₂ hp₃
    linarith only [hstrong]
  have hquadratic : 0 ≤ 12 * p ^ 2 + 12 * p - 36 := by
    nlinarith only [hsquare, hp₂]
  have hthird : 0 ≤ p - 2 * h := by linarith
  have hfourth : 0 ≤ 8 - p + 2 * h := by linarith
  have h₁ : 0 ≤ (p - 2) * (3 - p) * (5 * p ^ 2 + 7 * p + 6) := by
    positivity
  have h₂ : 0 ≤ h * boundaryCoefficient p := mul_nonneg hh₀ hC
  have h₃ : 0 ≤ h ^ 2 * (12 * p ^ 2 + 12 * p - 36) :=
    mul_nonneg (sq_nonneg h) hquadratic
  have h₄ : 0 ≤ h ^ 2 * (p - 2 * h) * (8 - p + 2 * h) :=
    mul_nonneg (mul_nonneg (sq_nonneg h) hthird) hfourth
  rw [ht, boundary_polynomial_identity]
  linarith only [h₁, h₂, h₃, h₄]

theorem boundary_polynomial_pos (p h t : ℝ)
    (hp₂ : 2 ≤ p) (hp₃ : p ≤ 3)
    (hh₀ : 0 ≤ h) (hhp : h ≤ p / 2)
    (ht : t = (p - 2) / 2 - h) :
    0 < boundaryPolynomial p t := by
  have hbound := boundary_polynomial_ge_twenty p h t hp₂ hp₃ hh₀ hhp ht
  linarith only [hbound]

end ShieldsKazarinoff.ReciprocalCutAlgebra
