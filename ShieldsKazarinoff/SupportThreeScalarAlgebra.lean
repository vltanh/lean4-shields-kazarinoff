import Mathlib

/-!
# Scalar algebra for the three-positive-height reduction

Source-only Lean draft: no compilation, elaboration, build, or CI was run.

This file contains exact rational bounds for `sqrt (1 + x)` and its reciprocal
cube, the two-Lipschitz bound for a sum of three pair maxima, and the scalar
contraction algebra used in `research/support_three_scalar_exclusion.md`.

It does not prove the remaining compact-domain positivity assertion, the
whole three-positive-height stationary case, or the unrestricted `5/2`
inequality. The rational surrogate is only a necessary-condition relaxation.
There are no admitted goals, custom axioms, or numerical proof premises.
-/

noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ShieldsKazarinoff.SupportThreeScalarAlgebra

/-! ## Two generic comparisons obtained by squaring -/

private lemma nonneg_le_of_sq_le_sq (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hsq : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra h
  have hba : b < a := lt_of_not_ge h
  have hp : 0 < (a - b) * (a + b) := by
    apply mul_pos (sub_pos.mpr hba)
    linarith
  nlinarith

/-- A polynomial lower bound for a square root, with a positive denominator. -/
theorem sqrt_lower_of_sq_bound (x N D : ℝ)
    (hx : 0 ≤ 1 + x) (hN : 0 ≤ N) (hD : 0 < D)
    (hpoly : N ^ 2 ≤ (1 + x) * D ^ 2) :
    N / D ≤ Real.sqrt (1 + x) := by
  apply (div_le_iff₀ hD).2
  have hs : (Real.sqrt (1 + x)) ^ 2 = 1 + x := Real.sq_sqrt hx
  have hsq : N ^ 2 ≤ (Real.sqrt (1 + x) * D) ^ 2 := by
    rw [mul_pow, hs]
    exact hpoly
  exact nonneg_le_of_sq_le_sq N (Real.sqrt (1 + x) * D) hN
    (mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hD)) hsq

/-- A polynomial upper bound for the reciprocal cube of a positive square root. -/
theorem inverse_cube_upper_of_sq_bound (x N D : ℝ)
    (hx : 0 < 1 + x) (hN : 0 ≤ N) (hD : 0 < D)
    (hpoly : D ^ 2 ≤ (1 + x) ^ 3 * N ^ 2) :
    1 / (Real.sqrt (1 + x)) ^ 3 ≤ N / D := by
  have hspos : 0 < Real.sqrt (1 + x) := Real.sqrt_pos.2 hx
  have hs : (Real.sqrt (1 + x)) ^ 2 = 1 + x :=
    Real.sq_sqrt (le_of_lt hx)
  have hs6 : ((Real.sqrt (1 + x)) ^ 3) ^ 2 = (1 + x) ^ 3 := by
    calc
      ((Real.sqrt (1 + x)) ^ 3) ^ 2 =
          ((Real.sqrt (1 + x)) ^ 2) ^ 3 := by ring
      _ = (1 + x) ^ 3 := by rw [hs]
  have hsq : D ^ 2 ≤ (N * (Real.sqrt (1 + x)) ^ 3) ^ 2 := by
    rw [mul_pow, hs6]
    nlinarith only [hpoly]
  have hcomp : D ≤ N * (Real.sqrt (1 + x)) ^ 3 :=
    nonneg_le_of_sq_le_sq D (N * (Real.sqrt (1 + x)) ^ 3)
      (le_of_lt hD) (mul_nonneg hN (le_of_lt (pow_pos hspos 3))) hsq
  apply (div_le_div_iff₀ (pow_pos hspos 3) hD).2
  simpa only [one_mul] using hcomp

/-! ## Exact rational radical bounds -/

def sqrtLower3Numerator (x : ℝ) : ℝ := 4 + 3 * x
def sqrtLower3Denominator (x : ℝ) : ℝ := 4 + x
def sqrtLower3 (x : ℝ) : ℝ := sqrtLower3Numerator x / sqrtLower3Denominator x

def sqrtLower7Numerator (x : ℝ) : ℝ :=
  64 + 112 * x + 56 * x ^ 2 + 7 * x ^ 3

def sqrtLower7Denominator (x : ℝ) : ℝ :=
  64 + 80 * x + 24 * x ^ 2 + x ^ 3

def sqrtLower7 (x : ℝ) : ℝ := sqrtLower7Numerator x / sqrtLower7Denominator x

def inverseCubeUpper23Numerator (x : ℝ) : ℝ := 160 + 96 * x + 6 * x ^ 2

def inverseCubeUpper23Denominator (x : ℝ) : ℝ :=
  160 + 336 * x + 210 * x ^ 2 + 35 * x ^ 3

def inverseCubeUpper23 (x : ℝ) : ℝ :=
  inverseCubeUpper23Numerator x / inverseCubeUpper23Denominator x

theorem sqrtLower3_identity (x : ℝ) :
    (1 + x) * (sqrtLower3Denominator x) ^ 2 -
      (sqrtLower3Numerator x) ^ 2 = x ^ 3 := by
  dsimp [sqrtLower3Numerator, sqrtLower3Denominator]
  ring

theorem sqrtLower7_identity (x : ℝ) :
    (1 + x) * (sqrtLower7Denominator x) ^ 2 -
      (sqrtLower7Numerator x) ^ 2 = x ^ 7 := by
  dsimp [sqrtLower7Numerator, sqrtLower7Denominator]
  ring

theorem inverseCubeUpper23_identity (x : ℝ) :
    (1 + x) ^ 3 * (inverseCubeUpper23Numerator x) ^ 2 -
      (inverseCubeUpper23Denominator x) ^ 2 = x ^ 6 * (36 * x + 35) := by
  dsimp [inverseCubeUpper23Numerator, inverseCubeUpper23Denominator]
  ring

theorem sqrtLower3_pos (x : ℝ) (hx : 0 ≤ x) : 0 < sqrtLower3 x := by
  dsimp [sqrtLower3, sqrtLower3Numerator, sqrtLower3Denominator]
  positivity

theorem sqrtLower7_pos (x : ℝ) (hx : 0 ≤ x) : 0 < sqrtLower7 x := by
  dsimp [sqrtLower7, sqrtLower7Numerator, sqrtLower7Denominator]
  positivity

theorem sqrtLower3_le (x : ℝ) (hx : 0 ≤ x) :
    sqrtLower3 x ≤ Real.sqrt (1 + x) := by
  apply sqrt_lower_of_sq_bound x (sqrtLower3Numerator x)
    (sqrtLower3Denominator x) (by linarith)
  · dsimp [sqrtLower3Numerator]
    positivity
  · dsimp [sqrtLower3Denominator]
    positivity
  · have hid := sqrtLower3_identity x
    have hp : 0 ≤ x ^ 3 := pow_nonneg hx 3
    linarith

theorem sqrtLower7_le (x : ℝ) (hx : 0 ≤ x) :
    sqrtLower7 x ≤ Real.sqrt (1 + x) := by
  apply sqrt_lower_of_sq_bound x (sqrtLower7Numerator x)
    (sqrtLower7Denominator x) (by linarith)
  · dsimp [sqrtLower7Numerator]
    positivity
  · dsimp [sqrtLower7Denominator]
    positivity
  · have hid := sqrtLower7_identity x
    have hp : 0 ≤ x ^ 7 := pow_nonneg hx 7
    linarith

/-- The quadratic/cubic rational upper bound is valid for every `x ≥ 0`. -/
theorem inverseCube_le_upper23 (x : ℝ) (hx : 0 ≤ x) :
    1 / (Real.sqrt (1 + x)) ^ 3 ≤ inverseCubeUpper23 x := by
  apply inverse_cube_upper_of_sq_bound x (inverseCubeUpper23Numerator x)
    (inverseCubeUpper23Denominator x) (by linarith)
  · dsimp [inverseCubeUpper23Numerator]
    positivity
  · dsimp [inverseCubeUpper23Denominator]
    positivity
  · have hid := inverseCubeUpper23_identity x
    have hp : 0 ≤ x ^ 6 * (36 * x + 35) := by positivity
    linarith

/-- A simpler, slightly weaker upper bound on the bounded radius domain. -/
theorem inverseCube_le_upper2 (x : ℝ) (hx : 0 ≤ x) (hupper : x ≤ 25 / 9) :
    1 / (Real.sqrt (1 + x)) ^ 3 ≤ 4 / (4 + 6 * x + x ^ 2) := by
  apply inverse_cube_upper_of_sq_bound x 4 (4 + 6 * x + x ^ 2) (by linarith)
  · norm_num
  · positivity
  · have hfactor : 0 ≤ 4 + 4 * x - x ^ 2 := by
      have hp : 0 ≤ x * (25 / 9 - x) :=
        mul_nonneg hx (sub_nonneg.mpr hupper)
      nlinarith
    have hp : 0 ≤ x ^ 2 * (4 + 4 * x - x ^ 2) :=
      mul_nonneg (sq_nonneg x) hfactor
    have hid : (1 + x) ^ 3 * (4 : ℝ) ^ 2 - (4 + 6 * x + x ^ 2) ^ 2 =
        x ^ 2 * (4 + 4 * x - x ^ 2) := by ring
    linarith

/-! ## The pair-maximum baseline -/

def pairMaxSum (a b c : ℝ) : ℝ := max a b + max a c + max b c

def Baseline (κ S a b c : ℝ) : Prop :=
  S + pairMaxSum a b c ≤ κ * (a + b + c)

theorem max_add_increments_le (a b da db : ℝ)
    (hda : 0 ≤ da) (hdb : 0 ≤ db) :
    max (a + da) (b + db) ≤ max a b + da + db := by
  apply max_le
  · linarith [le_max_left a b]
  · linarith [le_max_right a b]

/-- Each coordinate occurs in exactly two of the three pairs. -/
theorem pairMaxSum_add_increments_le (a b c da db dc : ℝ)
    (hda : 0 ≤ da) (hdb : 0 ≤ db) (hdc : 0 ≤ dc) :
    pairMaxSum (a + da) (b + db) (c + dc) ≤
      pairMaxSum a b c + 2 * (da + db + dc) := by
  have hab := max_add_increments_le a b da db hda hdb
  have hac := max_add_increments_le a c da dc hda hdc
  have hbc := max_add_increments_le b c db dc hdb hdc
  dsimp [pairMaxSum]
  linarith

/-- Baseline feasibility is preserved by increasing its three height variables,
provided that the fixed star sum is unchanged and `κ ≥ 2`. -/
theorem baseline_mono (κ S a b c a' b' c' : ℝ)
    (hκ : 2 ≤ κ) (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c')
    (h : Baseline κ S a b c) : Baseline κ S a' b' c' := by
  have hda : 0 ≤ a' - a := sub_nonneg.mpr ha
  have hdb : 0 ≤ b' - b := sub_nonneg.mpr hb
  have hdc : 0 ≤ c' - c := sub_nonneg.mpr hc
  have hm := pairMaxSum_add_increments_le a b c (a' - a) (b' - b) (c' - c)
    hda hdb hdc
  have ea : a + (a' - a) = a' := by ring
  have eb : b + (b' - b) = b' := by ring
  have ec : c + (c' - c) = c' := by ring
  rw [ea, eb, ec] at hm
  have hp : 0 ≤ (κ - 2) * ((a' - a) + (b' - b) + (c' - c)) :=
    mul_nonneg (sub_nonneg.mpr hκ) (add_nonneg (add_nonneg hda hdb) hdc)
  dsimp [Baseline] at h ⊢
  nlinarith only [h, hm, hp]

theorem max_scale (t a b : ℝ) (ht : 0 ≤ t) :
    max (t * a) (t * b) = t * max a b := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, max_eq_right (mul_le_mul_of_nonneg_left hab ht)]
  · rw [max_eq_left hba, max_eq_left (mul_le_mul_of_nonneg_left hba ht)]

theorem pairMaxSum_scale (t a b c : ℝ) (ht : 0 ≤ t) :
    pairMaxSum (t * a) (t * b) (t * c) = t * pairMaxSum a b c := by
  dsimp [pairMaxSum]
  rw [max_scale t a b ht, max_scale t a c ht, max_scale t b c ht]
  ring

theorem baseline_scale_iff (κ S a b c t : ℝ) (ht : 0 < t) :
    Baseline κ (t * S) (t * a) (t * b) (t * c) ↔ Baseline κ S a b c := by
  dsimp [Baseline]
  rw [pairMaxSum_scale t a b c (le_of_lt ht)]
  have hleft : t * S + t * pairMaxSum a b c = t * (S + pairMaxSum a b c) := by ring
  have hright : κ * (t * a + t * b + t * c) = t * (κ * (a + b + c)) := by ring
  rw [hleft, hright]
  exact mul_le_mul_left ht

/-! ## Secants and contraction -/

def secant (r : ℝ) : ℝ := Real.sqrt (1 + r ^ 2)
def starTerm (w r : ℝ) : ℝ := w / r ^ 2
def heightTerm (w r : ℝ) : ℝ := starTerm w r / secant r

theorem secant_pos (r : ℝ) : 0 < secant r := by
  apply Real.sqrt_pos.2
  nlinarith [sq_nonneg r]

theorem starTerm_nonneg (w r : ℝ) (hw : 0 ≤ w) : 0 ≤ starTerm w r := by
  exact div_nonneg hw (sq_nonneg r)

theorem secant_contract_le (r λ : ℝ) (hλ : 0 ≤ λ) (hλ1 : λ ≤ 1) :
    secant (λ * r) ≤ secant r := by
  apply Real.sqrt_le_sqrt
  have hsq : λ ^ 2 ≤ 1 := by nlinarith
  calc
    1 + (λ * r) ^ 2 = 1 + λ ^ 2 * r ^ 2 := by ring
    _ ≤ 1 + 1 * r ^ 2 :=
      add_le_add_left (mul_le_mul_of_nonneg_right hsq (sq_nonneg r)) 1
    _ = 1 + r ^ 2 := by ring

theorem quotient_secant_contract_le (b r λ : ℝ)
    (hb : 0 ≤ b) (hλ : 0 ≤ λ) (hλ1 : λ ≤ 1) :
    b / secant r ≤ b / secant (λ * r) := by
  exact div_le_div_of_nonneg_left hb (secant_pos (λ * r))
    (secant_contract_le r λ hλ hλ1)

theorem starTerm_contract (w r λ : ℝ) (hr : 0 < r) (hλ : 0 < λ) :
    starTerm w (λ * r) = (1 / λ ^ 2) * starTerm w r := by
  dsimp [starTerm]
  field_simp [ne_of_gt hr, ne_of_gt hλ] <;> ring

theorem heightTerm_contract (w r λ : ℝ) (hr : 0 < r) (hλ : 0 < λ) :
    heightTerm w (λ * r) =
      (1 / λ ^ 2) * (starTerm w r / secant (λ * r)) := by
  dsimp only [heightTerm]
  rw [starTerm_contract w r λ hr hλ]
  ring

/-- The complete baseline inequality survives a common radius contraction. -/
theorem baseline_contract (κ w₁ w₂ w₃ r₁ r₂ r₃ λ : ℝ)
    (hκ : 2 ≤ κ) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃)
    (hλ : 0 < λ) (hλ1 : λ ≤ 1)
    (h : Baseline κ (starTerm w₁ r₁ + starTerm w₂ r₂ + starTerm w₃ r₃)
      (heightTerm w₁ r₁) (heightTerm w₂ r₂) (heightTerm w₃ r₃)) :
    Baseline κ
      (starTerm w₁ (λ * r₁) + starTerm w₂ (λ * r₂) + starTerm w₃ (λ * r₃))
      (heightTerm w₁ (λ * r₁)) (heightTerm w₂ (λ * r₂))
      (heightTerm w₃ (λ * r₃)) := by
  have h₁ : heightTerm w₁ r₁ ≤ starTerm w₁ r₁ / secant (λ * r₁) :=
    quotient_secant_contract_le (starTerm w₁ r₁) r₁ λ
      (starTerm_nonneg w₁ r₁ hw₁) (le_of_lt hλ) hλ1
  have h₂ : heightTerm w₂ r₂ ≤ starTerm w₂ r₂ / secant (λ * r₂) :=
    quotient_secant_contract_le (starTerm w₂ r₂) r₂ λ
      (starTerm_nonneg w₂ r₂ hw₂) (le_of_lt hλ) hλ1
  have h₃ : heightTerm w₃ r₃ ≤ starTerm w₃ r₃ / secant (λ * r₃) :=
    quotient_secant_contract_le (starTerm w₃ r₃) r₃ λ
      (starTerm_nonneg w₃ r₃ hw₃) (le_of_lt hλ) hλ1
  have hm := baseline_mono κ
    (starTerm w₁ r₁ + starTerm w₂ r₂ + starTerm w₃ r₃)
    (heightTerm w₁ r₁) (heightTerm w₂ r₂) (heightTerm w₃ r₃)
    (starTerm w₁ r₁ / secant (λ * r₁))
    (starTerm w₂ r₂ / secant (λ * r₂))
    (starTerm w₃ r₃ / secant (λ * r₃)) hκ h₁ h₂ h₃ h
  rw [starTerm_contract w₁ r₁ λ hr₁ hλ, starTerm_contract w₂ r₂ λ hr₂ hλ,
    starTerm_contract w₃ r₃ λ hr₃ hλ,
    heightTerm_contract w₁ r₁ λ hr₁ hλ, heightTerm_contract w₂ r₂ λ hr₂ hλ,
    heightTerm_contract w₃ r₃ λ hr₃ hλ]
  have hsum : (1 / λ ^ 2) * starTerm w₁ r₁ + (1 / λ ^ 2) * starTerm w₂ r₂ +
      (1 / λ ^ 2) * starTerm w₃ r₃ =
      (1 / λ ^ 2) * (starTerm w₁ r₁ + starTerm w₂ r₂ + starTerm w₃ r₃) := by ring
  rw [hsum]
  exact (baseline_scale_iff κ
    (starTerm w₁ r₁ + starTerm w₂ r₂ + starTerm w₃ r₃)
    (starTerm w₁ r₁ / secant (λ * r₁))
    (starTerm w₂ r₂ / secant (λ * r₂))
    (starTerm w₃ r₃ / secant (λ * r₃)) (1 / λ ^ 2)
    (div_pos zero_lt_one (pow_pos hλ 2))).2 hm

theorem contraction_factor (κ r₁ r₂ r₃ : ℝ)
    (hκ : 0 < κ) (hs : 0 < r₁ + r₂ + r₃) (hbound : κ ≤ r₁ + r₂ + r₃) :
    0 < κ / (r₁ + r₂ + r₃) ∧ κ / (r₁ + r₂ + r₃) ≤ 1 ∧
      (κ / (r₁ + r₂ + r₃)) * r₁ + (κ / (r₁ + r₂ + r₃)) * r₂ +
        (κ / (r₁ + r₂ + r₃)) * r₃ = κ := by
  refine ⟨div_pos hκ hs, ?_, ?_⟩
  · apply (div_le_iff₀ hs).2
    simpa only [one_mul] using hbound
  · field_simp [ne_of_gt hs] <;> ring

theorem transverse_ratio_contract (w r λ : ℝ) (hr : 0 < r) (hλ : 0 < λ) :
    w / (λ * r) = (1 / λ) * (w / r) := by
  field_simp [ne_of_gt hr, ne_of_gt hλ] <;> ring

theorem transverse_triangle_contract (w₁ w₂ w₃ r₁ r₂ r₃ λ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃) (hλ : 0 < λ)
    (h : w₁ / r₁ ≤ w₂ / r₂ + w₃ / r₃) :
    w₁ / (λ * r₁) ≤ w₂ / (λ * r₂) + w₃ / (λ * r₃) := by
  rw [transverse_ratio_contract w₁ r₁ λ hr₁ hλ,
    transverse_ratio_contract w₂ r₂ λ hr₂ hλ,
    transverse_ratio_contract w₃ r₃ λ hr₃ hλ]
  calc
    (1 / λ) * (w₁ / r₁) ≤ (1 / λ) * (w₂ / r₂ + w₃ / r₃) :=
      mul_le_mul_of_nonneg_left h (le_of_lt (div_pos zero_lt_one hλ))
    _ = (1 / λ) * (w₂ / r₂) + (1 / λ) * (w₃ / r₃) := by ring

/-! ## A rational necessary-condition relaxation -/

def rationalHeight (w r : ℝ) : ℝ := starTerm w r / sqrtLower7 (r ^ 2)

theorem heightTerm_le_rationalHeight (w r : ℝ) (hw : 0 ≤ w) :
    heightTerm w r ≤ rationalHeight w r := by
  exact div_le_div_of_nonneg_left (starTerm_nonneg w r hw)
    (sqrtLower7_pos (r ^ 2) (sq_nonneg r))
    (sqrtLower7_le (r ^ 2) (sq_nonneg r))

/-- This implication only weakens the baseline; it is not the missing
compact-domain positivity assertion. -/
theorem baseline_rational_relaxation (κ w₁ w₂ w₃ r₁ r₂ r₃ : ℝ)
    (hκ : 2 ≤ κ) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (h : Baseline κ (starTerm w₁ r₁ + starTerm w₂ r₂ + starTerm w₃ r₃)
      (heightTerm w₁ r₁) (heightTerm w₂ r₂) (heightTerm w₃ r₃)) :
    Baseline κ (starTerm w₁ r₁ + starTerm w₂ r₂ + starTerm w₃ r₃)
      (rationalHeight w₁ r₁) (rationalHeight w₂ r₂) (rationalHeight w₃ r₃) := by
  exact baseline_mono κ _ _ _ _ _ _ _ hκ
    (heightTerm_le_rationalHeight w₁ r₁ hw₁)
    (heightTerm_le_rationalHeight w₂ r₂ hw₂)
    (heightTerm_le_rationalHeight w₃ r₃ hw₃) h

theorem weighted_inverseCube_relaxation (κ w r : ℝ)
    (hκ : 0 ≤ κ) (hw : 0 ≤ w) :
    κ * w * (1 / (secant r) ^ 3) ≤ κ * w * inverseCubeUpper23 (r ^ 2) := by
  exact mul_le_mul_of_nonneg_left
    (inverseCube_le_upper23 (r ^ 2) (sq_nonneg r)) (mul_nonneg hκ hw)

/-! ## The weak quadratic consequence of the comparison condition -/

/-- Three-term weighted Cauchy, proved by an explicit sum of squares. -/
theorem weighted_cauchy_three (w₁ w₂ w₃ D₁ D₂ D₃ : ℝ)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hD₃ : 0 < D₃) :
    (w₁ + w₂ + w₃) ^ 2 ≤
      (w₁ * D₁ + w₂ * D₂ + w₃ * D₃) * (w₁ / D₁ + w₂ / D₂ + w₃ / D₃) := by
  have hid :
      (w₁ * D₁ + w₂ * D₂ + w₃ * D₃) * (w₁ / D₁ + w₂ / D₂ + w₃ / D₃) -
        (w₁ + w₂ + w₃) ^ 2 =
      w₁ * w₂ * (D₁ - D₂) ^ 2 / (D₁ * D₂) +
      w₁ * w₃ * (D₁ - D₃) ^ 2 / (D₁ * D₃) +
      w₂ * w₃ * (D₂ - D₃) ^ 2 / (D₂ * D₃) := by
    field_simp [ne_of_gt hD₁, ne_of_gt hD₂, ne_of_gt hD₃] <;> ring
  have h₁₂ : 0 ≤ w₁ * w₂ * (D₁ - D₂) ^ 2 / (D₁ * D₂) := by positivity
  have h₁₃ : 0 ≤ w₁ * w₃ * (D₁ - D₃) ^ 2 / (D₁ * D₃) := by positivity
  have h₂₃ : 0 ≤ w₂ * w₃ * (D₂ - D₃) ^ 2 / (D₂ * D₃) := by positivity
  linarith only [hid, h₁₂, h₁₃, h₂₃]

/-- The inputs `c₁,c₂,c₃` here stand for the inverse secant cubes.
This is only a necessary consequence of the comparison condition. -/
theorem comparison_quadratic_consequence (κ w₁ w₂ w₃ c₁ c₂ c₃ : ℝ)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (hsum : w₁ + w₂ + w₃ = 1)
    (hD₁ : 0 < 2 * w₁ - 1 + κ * c₁)
    (hD₂ : 0 < 2 * w₂ - 1 + κ * c₂)
    (hD₃ : 0 < 2 * w₃ - 1 + κ * c₃)
    (hcomparison : w₁ / (2 * w₁ - 1 + κ * c₁) +
      w₂ / (2 * w₂ - 1 + κ * c₂) + w₃ / (2 * w₃ - 1 + κ * c₃) ≤ 1) :
    2 * (w₁ ^ 2 + w₂ ^ 2 + w₃ ^ 2) +
      κ * (w₁ * c₁ + w₂ * c₂ + w₃ * c₃) ≥ 2 := by
  let D₁ := 2 * w₁ - 1 + κ * c₁
  let D₂ := 2 * w₂ - 1 + κ * c₂
  let D₃ := 2 * w₃ - 1 + κ * c₃
  have hcs := weighted_cauchy_three w₁ w₂ w₃ D₁ D₂ D₃
    hw₁ hw₂ hw₃ hD₁ hD₂ hD₃
  have hTnonneg : 0 ≤ w₁ * D₁ + w₂ * D₂ + w₃ * D₃ := by
    exact add_nonneg (add_nonneg (mul_nonneg hw₁ (le_of_lt hD₁))
      (mul_nonneg hw₂ (le_of_lt hD₂))) (mul_nonneg hw₃ (le_of_lt hD₃))
  have hfrac : w₁ / D₁ + w₂ / D₂ + w₃ / D₃ ≤ 1 := hcomparison
  have hT : 1 ≤ w₁ * D₁ + w₂ * D₂ + w₃ * D₃ := by
    calc
      1 = (w₁ + w₂ + w₃) ^ 2 := by rw [hsum] <;> norm_num
      _ ≤ (w₁ * D₁ + w₂ * D₂ + w₃ * D₃) *
          (w₁ / D₁ + w₂ / D₂ + w₃ / D₃) := hcs
      _ ≤ w₁ * D₁ + w₂ * D₂ + w₃ * D₃ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hfrac hTnonneg
  dsimp [D₁, D₂, D₃] at hT
  nlinarith only [hT, hsum]

end ShieldsKazarinoff.SupportThreeScalarAlgebra
