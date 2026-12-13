module

public import ShieldsKazarinoff.DeficitData

/-!
# Scalar estimates for the deficit proof

The estimates follow from rational arithmetic and `(Real.sqrt 2) ^ 2 = 2`.
-/

@[expose] public section

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff

lemma sqrt_two_gt_seven_fifths : (7 : ℝ) / 5 < Real.sqrt 2 := by
  nlinarith [sqrt_two_sq, sqrt_two_pos]

lemma sqrt_two_lt_ten_sevenths : Real.sqrt 2 < (10 : ℝ) / 7 := by
  nlinarith [sqrt_two_sq, sqrt_two_pos]

lemma sqrt_two_gt_140_99 : (140 : ℝ) / 99 < Real.sqrt 2 := by
  nlinarith [sqrt_two_sq, sqrt_two_pos]

lemma sqrt_two_lt_99_70 : Real.sqrt 2 < (99 : ℝ) / 70 := by
  nlinarith [sqrt_two_sq, sqrt_two_pos]

lemma sqrt_two_gt_1393_985 : (1393 : ℝ) / 985 < Real.sqrt 2 := by
  nlinarith [sqrt_two_sq, sqrt_two_pos]

lemma sqrt_two_lt_577_408 : Real.sqrt 2 < (577 : ℝ) / 408 := by
  nlinarith [sqrt_two_sq, sqrt_two_pos]

lemma deficit_kappa_lt_three : kappa < 3 := by
  dsimp [kappa]
  nlinarith [sqrt_two_lt_ten_sevenths]

lemma kappa_gt_two : 2 < kappa := by
  dsimp [kappa]
  nlinarith [sqrt_two_gt_seven_fifths]

lemma cap_bound_lt_one : kappa - 2 < 1 := by
  linarith [deficit_kappa_lt_three]

lemma cap_bound_lt_five_sixths : kappa - 2 < (5 : ℝ) / 6 := by
  dsimp [kappa]
  nlinarith [sqrt_two_lt_99_70]

/-! ## The exact ellipse identity -/

lemma ellipse_gap_identity (K T x : ℝ) :
    2 * (K - T) * (T + x) ^ 2 - K * x * (K + T + x) =
      (K - T - x) * ((2 * T - K) * x + 2 * T ^ 2) := by
  ring

/-- A single deficit component is contained in the comparison ellipse.
The displayed polynomial identity is the only equation about `y` needed. -/
theorem ellipse_bound {T x y : ℝ} (hT : 2 ≤ T)
    (hx : 0 ≤ x) (hxa : x ≤ kappa - T)
    (hidentity : y ^ 2 * (T + x) ^ 2 =
      x ^ 2 * (kappa - T - x) * (kappa + T + x)) :
    y ^ 2 ≤ ((kappa - T) / Real.sqrt 2) * x * (kappa - T - x) := by
  have hTx : 0 < T + x := by linarith
  have hD : 0 < (T + x) ^ 2 := sq_pos_of_pos hTx
  have hleft : 0 ≤ (2 * T - kappa) * x + 2 * T ^ 2 := by
    have : 0 ≤ 2 * T - kappa := by linarith [deficit_kappa_lt_three]
    positivity
  have hfactor : kappa * x * (kappa + T + x) ≤
      2 * (kappa - T) * (T + x) ^ 2 := by
    have h := mul_nonneg (sub_nonneg.mpr hxa) hleft
    nlinarith only [h, ellipse_gap_identity kappa T x]
  have hvar : 0 ≤ x * (kappa - T - x) :=
    mul_nonneg hx (sub_nonneg.mpr hxa)
  have hscaled : (kappa * y ^ 2) * (T + x) ^ 2 ≤
      (2 * (kappa - T) * x * (kappa - T - x)) * (T + x) ^ 2 := by
    calc
      _ = kappa * (x ^ 2 * (kappa - T - x) * (kappa + T + x)) := by
        rw [mul_assoc, hidentity]
      _ = (kappa * x * (kappa + T + x)) *
          (x * (kappa - T - x)) := by ring
      _ ≤ (2 * (kappa - T) * (T + x) ^ 2) *
          (x * (kappa - T - x)) := mul_le_mul_of_nonneg_right hfactor hvar
      _ = _ := by ring
  have hc := (mul_le_mul_iff_left₀ hD).mp hscaled
  have hc' : y ^ 2 * Real.sqrt 2 ≤ (kappa - T) * x * (kappa - T - x) := by
    dsimp [kappa] at hc ⊢
    nlinarith only [hc]
  calc
    y ^ 2 ≤ ((kappa - T) * x * (kappa - T - x)) / Real.sqrt 2 :=
      (le_div_iff₀ sqrt_two_pos).2 hc'
    _ = _ := by ring

/-- The ellipse bound is strict away from both horizontal endpoints. -/
theorem ellipse_bound_strict {T x y : ℝ} (hT : 2 ≤ T)
    (hx : 0 < x) (hxa : x < kappa - T)
    (hidentity : y ^ 2 * (T + x) ^ 2 =
      x ^ 2 * (kappa - T - x) * (kappa + T + x)) :
    y ^ 2 < ((kappa - T) / Real.sqrt 2) * x * (kappa - T - x) := by
  have hTx : 0 < T + x := by linarith
  have hD : 0 < (T + x) ^ 2 := sq_pos_of_pos hTx
  have hleft : 0 < (2 * T - kappa) * x + 2 * T ^ 2 := by
    have : 0 < 2 * T - kappa := by linarith [deficit_kappa_lt_three]
    positivity
  have hfactor : kappa * x * (kappa + T + x) <
      2 * (kappa - T) * (T + x) ^ 2 := by
    have h := mul_pos (sub_pos.mpr hxa) hleft
    nlinarith only [h, ellipse_gap_identity kappa T x]
  have hvar : 0 < x * (kappa - T - x) :=
    mul_pos hx (sub_pos.mpr hxa)
  have hscaled : (kappa * y ^ 2) * (T + x) ^ 2 <
      (2 * (kappa - T) * x * (kappa - T - x)) * (T + x) ^ 2 := by
    calc
      _ = kappa * (x ^ 2 * (kappa - T - x) * (kappa + T + x)) := by
        rw [mul_assoc, hidentity]
      _ = (kappa * x * (kappa + T + x)) *
          (x * (kappa - T - x)) := by ring
      _ < (2 * (kappa - T) * (T + x) ^ 2) *
          (x * (kappa - T - x)) := mul_lt_mul_of_pos_right hfactor hvar
      _ = _ := by ring
  have hc := (mul_lt_mul_iff_left₀ hD).mp hscaled
  have hc' : y ^ 2 * Real.sqrt 2 < (kappa - T) * x * (kappa - T - x) := by
    dsimp [kappa] at hc ⊢
    nlinarith only [hc]
  calc
    y ^ 2 < ((kappa - T) * x * (kappa - T - x)) / Real.sqrt 2 :=
      (lt_div_iff₀ sqrt_two_pos).2 hc'
    _ = _ := by ring

/-! ## Exact constants in the face estimates -/

def interiorConstant : ℝ := (9250 - 5825 * Real.sqrt 2) / 1024

lemma interiorConstant_lt_one : interiorConstant < 1 := by
  dsimp [interiorConstant]
  nlinarith [sqrt_two_sq, sqrt_two_pos]

lemma lowerSmallConstant_lt_one :
    (3096 - 2160 * Real.sqrt 2) / 49 < (1 : ℝ) := by
  nlinarith [sqrt_two_sq, sqrt_two_pos]

lemma lowerEdgeConstant_lt_one :
    (1203635 : ℝ) / 9408 -
      (851285401 : ℝ) / 9483264 * Real.sqrt 2 < 1 := by
  nlinarith [sqrt_two_gt_1393_985]

lemma oneUpperConstant₁_lt_one : (319 : ℝ) / 320 < 1 := by norm_num
lemma oneUpperConstant₂_lt_one : (4187 : ℝ) / 4500 < 1 := by norm_num
lemma oneUpperConstant₃_lt_one : (289 : ℝ) / 576 < 1 := by norm_num
lemma twoUpperConstant₁_lt_one : (6191001 : ℝ) / 6272000 < 1 := by norm_num
lemma twoUpperConstant₂_lt_one : (16014717013 : ℝ) / 16044682500 < 1 := by norm_num

/-- The reciprocal estimate used in the interior critical-point bound. -/
lemma reciprocal_lower (t : ℝ) (ht : 0 < t) :
    Real.sqrt 2 - t / 2 ≤ 1 / t := by
  apply (le_div_iff₀ ht).2
  nlinarith [sq_nonneg (t - Real.sqrt 2), sqrt_two_sq]

/-- The arithmetic-geometric-mean step is a square, without a positivity
assumption on either factor. -/
lemma interior_product_le_square (a d t : ℝ) :
    (a + 2 * d) * (a + 2 * t * d) ≤ (a + (1 + t) * d) ^ 2 := by
  nlinarith [sq_nonneg ((t - 1) * d)]

lemma interior_g_bound (t : ℝ) (ht : 0 < t) :
    (kappa - 2) + (1 + t) * (kappa - t - 1 / t) ≤
      (5 : ℝ) / 2 * Real.sqrt 2 - 15 / 16 := by
  have hrec := reciprocal_lower t ht
  have hsquare := sq_nonneg (t - (2 * Real.sqrt 2 - 1 / 2) / 2)
  have hcancel : t * (1 / t) = 1 := by field_simp [ht.ne']
  dsimp [kappa]
  nlinarith only [hrec, hsquare, hcancel, sqrt_two_sq]

/-- The final one-variable estimate for fully interior critical points. -/
theorem interior_symmetric_bound (t : ℝ) (ht : 0 < t)
    (hd : 0 < kappa - t - 1 / t) :
    (kappa - 2) / (4 * Real.sqrt 2) *
      ((kappa - 2) + 2 * (kappa - t - 1 / t)) *
      ((kappa - 2) + 2 * t * (kappa - t - 1 / t)) ≤ interiorConstant := by
  let a : ℝ := kappa - 2
  let d : ℝ := kappa - t - 1 / t
  have ha : 0 < a := by dsimp [a]; linarith [kappa_gt_two]
  have hd' : 0 < d := hd
  have hg : 0 ≤ a + (1 + t) * d := by positivity
  have hgb : a + (1 + t) * d ≤ (5 : ℝ) / 2 * Real.sqrt 2 - 15 / 16 :=
    interior_g_bound t ht
  have hb : 0 ≤ (5 : ℝ) / 2 * Real.sqrt 2 - 15 / 16 := by
    linarith [sqrt_two_gt_seven_fifths]
  have hp := interior_product_le_square a d t
  have hp' : (a + 2 * d) * (a + 2 * t * d) ≤
      ((5 : ℝ) / 2 * Real.sqrt 2 - 15 / 16) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hgb) (add_nonneg hg hb)]
  have hc : 0 ≤ a / (4 * Real.sqrt 2) := by positivity
  calc
    _ = (a / (4 * Real.sqrt 2)) * ((a + 2 * d) * (a + 2 * t * d)) := by
      dsimp [a, d]
      ring
    _ ≤ (a / (4 * Real.sqrt 2)) *
        ((5 : ℝ) / 2 * Real.sqrt 2 - 15 / 16) ^ 2 :=
      mul_le_mul_of_nonneg_left hp' hc
    _ = interiorConstant := by
      have hs₃ : (Real.sqrt (2 : ℝ)) ^ 3 = 2 * Real.sqrt 2 := by
        calc
          _ = Real.sqrt 2 * (Real.sqrt 2) ^ 2 := by ring
          _ = _ := by rw [sqrt_two_sq]; ring
      dsimp [a, kappa, interiorConstant]
      field_simp [ne_of_gt sqrt_two_pos]
      ring_nf
      simp only [sqrt_two_sq, hs₃]
      <;> ring

end ShieldsKazarinoff
