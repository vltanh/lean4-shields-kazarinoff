import Mathlib

/-!
# An algebraic proof of the Hornich–Hlawka inequality

Uncompiled source draft. The argument is Hlawka's classical algebraic
proof, reproduced in Marinescu–Niculescu, *A New Look at the
Hornich-Hlawka Inequality* (2025), §1:
https://doi.org/10.1007/s00025-025-02464-9

The Fréchet squared-norm identity converts the defect, multiplied by a
nonnegative norm sum, into three products of triangle deficits. There is
no integration, finite-dimensional reduction, or numerical certificate.
-/

noncomputable section
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.Hlawka

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The squared-norm identity behind the algebraic Hlawka proof. -/
lemma frechet_norm_sq (x y z : E) :
    ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 + ‖x + y + z‖ ^ 2 =
      ‖x + y‖ ^ 2 + ‖y + z‖ ^ 2 + ‖z + x‖ ^ 2 := by
  simp only [norm_add_sq_real, inner_add_left, inner_add_right]
  rw [real_inner_comm x z]
  ring

/-- Hlawka's defect identity. Each factor on the right is a triangle
deficit, including the factors obtained by subtracting a vector from the
three-vector sum. -/
lemma hlawka_defect_identity (x y z : E) :
    ((‖x‖ + ‖y‖ + ‖z‖ + ‖x + y + z‖) -
        (‖x + y‖ + ‖y + z‖ + ‖z + x‖)) *
        (‖x‖ + ‖y‖ + ‖z‖ + ‖x + y + z‖) =
      (‖x‖ + ‖y‖ - ‖x + y‖) * (‖z‖ + ‖x + y + z‖ - ‖x + y‖) +
      (‖y‖ + ‖z‖ - ‖y + z‖) * (‖x‖ + ‖x + y + z‖ - ‖y + z‖) +
      (‖z‖ + ‖x‖ - ‖z + x‖) * (‖y‖ + ‖x + y + z‖ - ‖z + x‖) := by
  nlinarith only [frechet_norm_sq x y z]

private lemma complementary_pair_bounds (x y z : E) :
    ‖x + y‖ ≤ ‖z‖ + ‖x + y + z‖ ∧
    ‖y + z‖ ≤ ‖x‖ + ‖x + y + z‖ ∧
    ‖z + x‖ ≤ ‖y‖ + ‖x + y + z‖ := by
  have hxy := norm_sub_le (x + y + z) z
  have hyz := norm_sub_le (x + y + z) x
  have hzx := norm_sub_le (x + y + z) y
  have exy : x + y + z - z = x + y := by abel
  have eyz : x + y + z - x = y + z := by abel
  have ezx : x + y + z - y = z + x := by abel
  rw [exy] at hxy
  rw [eyz] at hyz
  rw [ezx] at hzx
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Hornich–Hlawka in an arbitrary real inner-product space. -/
theorem hlawka (x y z : E) :
    ‖x + y‖ + ‖y + z‖ + ‖z + x‖ ≤
      ‖x‖ + ‖y‖ + ‖z‖ + ‖x + y + z‖ := by
  obtain ⟨hxy, hyz, hzx⟩ := complementary_pair_bounds x y z
  have pxy := mul_nonneg (sub_nonneg.mpr (norm_add_le x y)) (sub_nonneg.mpr hxy)
  have pyz := mul_nonneg (sub_nonneg.mpr (norm_add_le y z)) (sub_nonneg.mpr hyz)
  have pzx := mul_nonneg (sub_nonneg.mpr (norm_add_le z x)) (sub_nonneg.mpr hzx)
  let A : ℝ := ‖x‖ + ‖y‖ + ‖z‖ + ‖x + y + z‖
  let B : ℝ := ‖x + y‖ + ‖y + z‖ + ‖z + x‖
  have hprod : 0 ≤ (A - B) * A := by
    dsimp [A, B]
    rw [hlawka_defect_identity]
    exact add_nonneg (add_nonneg pxy pyz) pzx
  change B ≤ A
  by_cases hA : A = 0
  · have hxnorm : ‖x‖ = 0 := by
      dsimp [A] at hA
      linarith [norm_nonneg x, norm_nonneg y, norm_nonneg z,
        norm_nonneg (x + y + z)]
    have hynorm : ‖y‖ = 0 := by
      dsimp [A] at hA
      linarith [norm_nonneg x, norm_nonneg y, norm_nonneg z,
        norm_nonneg (x + y + z)]
    have hznorm : ‖z‖ = 0 := by
      dsimp [A] at hA
      linarith [norm_nonneg x, norm_nonneg y, norm_nonneg z,
        norm_nonneg (x + y + z)]
    simp [A, B, norm_eq_zero.mp hxnorm, norm_eq_zero.mp hynorm,
      norm_eq_zero.mp hznorm]
  · have hApos : 0 < A := lt_of_le_of_ne
      (by dsimp [A]; positivity) (Ne.symm hA)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hprod hApos)

/-- A strict form when the first product of triangle deficits is positive.
These are ordinary norm inequalities; no Hlawka conclusion is assumed. -/
theorem hlawka_strict (x y z : E)
    (hxy : ‖x + y‖ < ‖x‖ + ‖y‖)
    (hcomplement : ‖x + y‖ < ‖z‖ + ‖x + y + z‖) :
    ‖x + y‖ + ‖y + z‖ + ‖z + x‖ <
      ‖x‖ + ‖y‖ + ‖z‖ + ‖x + y + z‖ := by
  obtain ⟨_, hyz, hzx⟩ := complementary_pair_bounds x y z
  have pxy := mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hcomplement)
  have pyz := mul_nonneg (sub_nonneg.mpr (norm_add_le y z)) (sub_nonneg.mpr hyz)
  have pzx := mul_nonneg (sub_nonneg.mpr (norm_add_le z x)) (sub_nonneg.mpr hzx)
  have hprod : 0 <
      ((‖x‖ + ‖y‖ + ‖z‖ + ‖x + y + z‖) -
        (‖x + y‖ + ‖y + z‖ + ‖z + x‖)) *
        (‖x‖ + ‖y‖ + ‖z‖ + ‖x + y + z‖) := by
    rw [hlawka_defect_identity]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg pxy pyz) pzx
  have hsum : 0 ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖x + y + z‖ := by positivity
  by_contra h
  have hdiff :
      (‖x‖ + ‖y‖ + ‖z‖ + ‖x + y + z‖) -
        (‖x + y‖ + ‖y + z‖ + ‖z + x‖) ≤ 0 := by linarith
  exact (not_le_of_gt hprod) (mul_nonpos_of_nonpos_of_nonneg hdiff hsum)

/-- For four balanced vectors, the three opposite-pair norms have sum at
most the sum of the four vector norms. -/
theorem balanced_four_pair_norm_le (x y z w : E)
    (hbalance : x + y + z + w = 0) :
    ‖x + y‖ + ‖x + z‖ + ‖x + w‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖w‖ := by
  have hsum : x + y + z = -w := eq_neg_of_add_eq_zero_left hbalance
  have hopposite : y + z = -(x + w) := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [add_assoc, add_comm, add_left_comm] using hbalance
  have h := hlawka x y z
  rw [hsum, hopposite, norm_neg, norm_neg] at h
  simpa only [add_assoc, add_comm, add_left_comm] using h

/-- The balanced inequality is strict when the two pairs in one pairing
both have strict triangle inequalities. -/
theorem balanced_four_pair_norm_lt (x y z w : E)
    (hbalance : x + y + z + w = 0)
    (hxy : ‖x + y‖ < ‖x‖ + ‖y‖)
    (hzw : ‖z + w‖ < ‖z‖ + ‖w‖) :
    ‖x + y‖ + ‖x + z‖ + ‖x + w‖ < ‖x‖ + ‖y‖ + ‖z‖ + ‖w‖ := by
  have hsum : x + y + z = -w := eq_neg_of_add_eq_zero_left hbalance
  have hopposite : y + z = -(x + w) := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [add_assoc, add_comm, add_left_comm] using hbalance
  have hpair : x + y = -(z + w) := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [add_assoc] using hbalance
  have hcomplement : ‖x + y‖ < ‖z‖ + ‖x + y + z‖ := by
    rw [hsum, hpair, norm_neg, norm_neg]
    exact hzw
  have h := hlawka_strict x y z hxy hcomplement
  rw [hsum, hopposite, norm_neg, norm_neg] at h
  simpa only [add_assoc, add_comm, add_left_comm] using h

/-- The normalized form used for enclosing unit quadruples. -/
theorem balanced_unit_pair_norm_sum_le_one (u : Fin 4 → E) (a : Fin 4 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (ha : ∀ i, 0 ≤ a i)
    (hsum : (∑ i, a i) = 1) (hbalance : (∑ i, a i • u i) = 0) :
    ‖a 0 • u 0 + a 1 • u 1‖ + ‖a 0 • u 0 + a 2 • u 2‖ +
      ‖a 0 • u 0 + a 3 • u 3‖ ≤ 1 := by
  have hb : a 0 • u 0 + a 1 • u 1 + a 2 • u 2 + a 3 • u 3 = 0 := by
    simpa only [Fin.sum_univ_four] using hbalance
  have hs : a 0 + a 1 + a 2 + a 3 = 1 := by
    simpa only [Fin.sum_univ_four] using hsum
  have h := balanced_four_pair_norm_le (a 0 • u 0) (a 1 • u 1)
    (a 2 • u 2) (a 3 • u 3) hb
  simpa only [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (ha 0), abs_of_nonneg (ha 1),
    abs_of_nonneg (ha 2), abs_of_nonneg (ha 3),
    hu 0, hu 1, hu 2, hu 3, mul_one, hs] using h

/-- Distinct unit directions give a strict triangle inequality under
positive scaling. The strictness is proved from the squared distance. -/
lemma norm_add_lt_of_unit_ne (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hne : u ≠ v) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ‖a • u + b • v‖ < a + b := by
  have hdist : 0 < ‖u - v‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hsub := norm_sub_sq_real u v
  rw [hu, hv] at hsub
  have hinner : ⟪u, v⟫_ℝ < 1 := by nlinarith
  have hadd := norm_add_sq_real (a • u) (b • v)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb,
    hu, hv, mul_one, real_inner_smul_left, real_inner_smul_right] at hadd
  have hcross : 0 < 2 * a * b * (1 - ⟪u, v⟫_ℝ) :=
    mul_pos (mul_pos (mul_pos (by norm_num) ha) hb) (sub_pos.mpr hinner)
  have hsquares : ‖a • u + b • v‖ ^ 2 < (a + b) ^ 2 := by
    nlinarith only [hadd, hcross]
  exact (sq_lt_sq₀ (norm_nonneg _) (le_of_lt (add_pos ha hb))).mp hsquares

/-- A strict normalized form requiring only two pairs of distinct unit
directions and four positive balancing coefficients. -/
theorem balanced_unit_pair_norm_sum_lt_one (u : Fin 4 → E) (a : Fin 4 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (ha : ∀ i, 0 < a i)
    (hsum : (∑ i, a i) = 1) (hbalance : (∑ i, a i • u i) = 0)
    (h01 : u 0 ≠ u 1) (h23 : u 2 ≠ u 3) :
    ‖a 0 • u 0 + a 1 • u 1‖ + ‖a 0 • u 0 + a 2 • u 2‖ +
      ‖a 0 • u 0 + a 3 • u 3‖ < 1 := by
  have hb : a 0 • u 0 + a 1 • u 1 + a 2 • u 2 + a 3 • u 3 = 0 := by
    simpa only [Fin.sum_univ_four] using hbalance
  have hs : a 0 + a 1 + a 2 + a 3 = 1 := by
    simpa only [Fin.sum_univ_four] using hsum
  have hn : ∀ i, ‖a i • u i‖ = a i := by
    intro i
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha i), hu i, mul_one]
  have hxy : ‖a 0 • u 0 + a 1 • u 1‖ < ‖a 0 • u 0‖ + ‖a 1 • u 1‖ := by
    rw [hn 0, hn 1]
    exact norm_add_lt_of_unit_ne (u 0) (u 1) (hu 0) (hu 1) h01
      (a 0) (a 1) (ha 0) (ha 1)
  have hzw : ‖a 2 • u 2 + a 3 • u 3‖ < ‖a 2 • u 2‖ + ‖a 3 • u 3‖ := by
    rw [hn 2, hn 3]
    exact norm_add_lt_of_unit_ne (u 2) (u 3) (hu 2) (hu 3) h23
      (a 2) (a 3) (ha 2) (ha 3)
  have h := balanced_four_pair_norm_lt (a 0 • u 0) (a 1 • u 1)
    (a 2 • u 2) (a 3 • u 3) hb hxy hzw
  simpa only [hn 0, hn 1, hn 2, hn 3, hs] using h

end ShieldsKazarinoff.Hlawka
