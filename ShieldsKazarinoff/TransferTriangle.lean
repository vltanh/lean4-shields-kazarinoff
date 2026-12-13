import ShieldsKazarinoff.CommonGeometry
import ShieldsKazarinoff.PlanesCircle

/-!
# The weighted triangle ingredient

Uncompiled source draft with no admitted goals.  Zero vertices are handled
directly.  Zero barycentric coefficients are retained throughout the Gram
argument, so no limiting or approximation theorem is needed.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff

def triangleHull (A B C : E3) : Set E3 := convexHull ℝ {A, B, C}

def segmentDistance (A B : E3) : ℝ := Metric.infDist 0 (segment ℝ A B)

def unitVector (A : E3) : E3 := ‖A‖⁻¹ • A

lemma norm_unitVector (A : E3) (hA : A ≠ 0) : ‖unitVector A‖ = 1 := by
  have hr : 0 < ‖A‖ := norm_pos_iff.mpr hA
  rw [unitVector, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  exact inv_mul_cancel₀ (ne_of_gt hr)

lemma radius_smul_unitVector (A : E3) (hA : A ≠ 0) : ‖A‖ • unitVector A = A := by
  rw [unitVector, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hA), one_smul]

def halfAngle (u v : E3) : ℝ := Real.sqrt ((1 + ⟪u, v⟫_ℝ) / 2)

lemma halfAngle_nonneg (u v : E3) : 0 ≤ halfAngle u v := Real.sqrt_nonneg _

lemma halfAngle_sq (u v : E3) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    2 * halfAngle u v ^ 2 = 1 + ⟪u, v⟫_ℝ := by
  have hn := norm_add_sq_real u v
  rw [hu, hv] at hn
  have hrad : 0 ≤ (1 + ⟪u, v⟫_ℝ) / 2 := by nlinarith [sq_nonneg ‖u + v‖]
  dsimp [halfAngle]
  rw [Real.sq_sqrt hrad]
  ring

/-- The determinant calculation needs only a nonzero sum of balancing
coefficients, with no division by any individual coefficient. -/
lemma balanced_unit_gram_det_zero (u v w : E3)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (a b c : ℝ) (hs : 0 < a + b + c)
    (hbal : a • u + b • v + c • w = 0) :
    1 + 2 * ⟪u, v⟫_ℝ * ⟪u, w⟫_ℝ * ⟪v, w⟫_ℝ -
      ⟪u, v⟫_ℝ ^ 2 - ⟪u, w⟫_ℝ ^ 2 - ⟪v, w⟫_ℝ ^ 2 = 0 := by
  have h0 := congrArg (fun X : E3 => ⟪u, X⟫_ℝ) hbal
  have h1 := congrArg (fun X : E3 => ⟪v, X⟫_ℝ) hbal
  have h2 := congrArg (fun X : E3 => ⟪w, X⟫_ℝ) hbal
  simp only [inner_add_right, inner_smul_right, inner_zero_right,
    real_inner_self_eq_norm_sq, hu, hv, hw, one_pow, mul_one] at h0 h1 h2
  rw [real_inner_comm u v] at h1
  rw [real_inner_comm u w, real_inner_comm v w] at h2
  let D : ℝ := 1 + 2 * ⟪u, v⟫_ℝ * ⟪u, w⟫_ℝ * ⟪v, w⟫_ℝ -
    ⟪u, v⟫_ℝ ^ 2 - ⟪u, w⟫_ℝ ^ 2 - ⟪v, w⟫_ℝ ^ 2
  have haD : a * D = 0 := by
    dsimp [D]
    linear_combination (1 - ⟪v, w⟫_ℝ ^ 2) * h0 +
      (⟪u, w⟫_ℝ * ⟪v, w⟫_ℝ - ⟪u, v⟫_ℝ) * h1 +
      (⟪u, v⟫_ℝ * ⟪v, w⟫_ℝ - ⟪u, w⟫_ℝ) * h2
  have hbD : b * D = 0 := by
    dsimp [D]
    linear_combination (⟪u, w⟫_ℝ * ⟪v, w⟫_ℝ - ⟪u, v⟫_ℝ) * h0 +
      (1 - ⟪u, w⟫_ℝ ^ 2) * h1 +
      (⟪u, v⟫_ℝ * ⟪u, w⟫_ℝ - ⟪v, w⟫_ℝ) * h2
  have hcD : c * D = 0 := by
    dsimp [D]
    linear_combination (⟪u, v⟫_ℝ * ⟪v, w⟫_ℝ - ⟪u, w⟫_ℝ) * h0 +
      (⟪u, v⟫_ℝ * ⟪u, w⟫_ℝ - ⟪v, w⟫_ℝ) * h1 +
      (1 - ⟪u, v⟫_ℝ ^ 2) * h2
  have hD : (a + b + c) * D = 0 := by linear_combination haD + hbD + hcD
  exact (mul_eq_zero.mp hD).resolve_left (ne_of_gt hs)

lemma balanced_halfAngle_identity (u v w : E3)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : 0 < a + b + c) (hbal : a • u + b • v + c • w = 0) :
    halfAngle u v ^ 2 + halfAngle u w ^ 2 + halfAngle v w ^ 2 +
      2 * halfAngle u v * halfAngle u w * halfAngle v w = 1 := by
  have hn := balanced_unit_triple_sum_norm_le_one ha hb hc hs hu hv hw hbal
  have hnorm : ‖u + v + w‖ ^ 2 =
      3 + 2 * (⟪u, v⟫_ℝ + ⟪u, w⟫_ℝ + ⟪v, w⟫_ℝ) := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, hu, hv, hw]
    ring
  have hsum : ⟪u, v⟫_ℝ + ⟪u, w⟫_ℝ + ⟪v, w⟫_ℝ ≤ -1 := by
    nlinarith [norm_nonneg (u + v + w)]
  have hdet := balanced_unit_gram_det_zero u v w hu hv hw a b c hs hbal
  have h01 := halfAngle_sq u v hu hv
  have h02 := halfAngle_sq u w hu hw
  have h12 := halfAngle_sq v w hv hw
  have hg01 : ⟪u, v⟫_ℝ = 2 * halfAngle u v ^ 2 - 1 := by linarith
  have hg02 : ⟪u, w⟫_ℝ = 2 * halfAngle u w ^ 2 - 1 := by linarith
  have hg12 : ⟪v, w⟫_ℝ = 2 * halfAngle v w ^ 2 - 1 := by linarith
  have hleft : 0 ≤ 1 - halfAngle u v ^ 2 - halfAngle u w ^ 2 - halfAngle v w ^ 2 := by
    linarith
  have hright : 0 ≤ 2 * halfAngle u v * halfAngle u w * halfAngle v w := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (halfAngle_nonneg _ _)) (halfAngle_nonneg _ _)) (halfAngle_nonneg _ _)
  have hsquares :
      (1 - halfAngle u v ^ 2 - halfAngle u w ^ 2 - halfAngle v w ^ 2) ^ 2 =
        (2 * halfAngle u v * halfAngle u w * halfAngle v w) ^ 2 := by
    rw [hg01, hg02, hg12] at hdet
    linear_combination -(1 / 4 : ℝ) * hdet
  have heq := (sq_eq_sq₀ hleft hright).mp hsquares
  linarith

/-- A scalar square completion proves the half-angle matrix is positive
semidefinite, including its singular endpoint cases. -/
lemma halfAngle_quadratic_nonneg (a b c X Y Z : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hdet : a ^ 2 + b ^ 2 + c ^ 2 + 2 * a * b * c = 1) :
    2 * (a * X * Y + b * X * Z + c * Y * Z) ≤ X ^ 2 + Y ^ 2 + Z ^ 2 := by
  let Q : ℝ := X ^ 2 + Y ^ 2 + Z ^ 2 -
    2 * (a * X * Y + b * X * Z + c * Y * Z)
  have hprod : 0 ≤ 2 * a * b * c := by positivity
  have ha_sq : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg b, sq_nonneg c]
  have hQ : 0 ≤ Q := by
    by_cases hA : 0 < 1 - a ^ 2
    · have hid : (1 - a ^ 2) * Q =
          ((1 - a ^ 2) * Y - (c + a * b) * Z) ^ 2 +
          (1 - a ^ 2) * (X - a * Y - b * Z) ^ 2 := by
        dsimp [Q]
        linear_combination -(Z ^ 2) * hdet
      have hnonneg : 0 ≤ (1 - a ^ 2) * Q := by
        rw [hid]
        exact add_nonneg (sq_nonneg _) (mul_nonneg hA.le (sq_nonneg _))
      exact nonneg_of_mul_nonneg_left hnonneg hA
    · have ha1 : a = 1 := by nlinarith
      have hbc : 0 ≤ 2 * b * c := by positivity
      have hb0 : b = 0 := by rw [ha1] at hdet; nlinarith [sq_nonneg c, hbc]
      have hc0 : c = 0 := by rw [ha1, hb0] at hdet; nlinarith
      dsimp [Q]
      rw [ha1, hb0, hc0]
      nlinarith [sq_nonneg (X - Y), sq_nonneg Z]
  dsimp [Q] at hQ
  linarith

/-- The angle-bisector comparison point gives the sharp segment bound. -/
lemma segmentDistance_le_halfAngle (u v : E3) (r s : ℝ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hr : 0 < r) (hs : 0 < s) :
    segmentDistance (r • u) (s • v) ≤
      Real.sqrt r * Real.sqrt s * halfAngle u v := by
  have hrs : 0 < r + s := add_pos hr hs
  let k : ℝ := r * s / (r + s)
  let X : E3 := k • (u + v)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hweight : s / (r + s) + r / (r + s) = 1 := by
    field_simp [ne_of_gt hrs] <;> ring
  have hcoef1 : s / (r + s) * r = k := by dsimp [k]; ring
  have hcoef2 : r / (r + s) * s = k := by dsimp [k]; ring
  have hX : X ∈ segment ℝ (r • u) (s • v) := by
    refine ⟨s / (r + s), r / (r + s), by positivity, by positivity, hweight, ?_⟩
    rw [smul_smul, smul_smul, hcoef1, hcoef2, ← smul_add]
  have hnsq : ‖u + v‖ ^ 2 = (2 * halfAngle u v) ^ 2 := by
    rw [norm_add_sq_real, hu, hv]
    nlinarith [halfAngle_sq u v hu hv]
  have hnorm : ‖u + v‖ = 2 * halfAngle u v :=
    (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (halfAngle_nonneg _ _))).mp hnsq
  have hrt := Real.sq_sqrt hr.le
  have hst := Real.sq_sqrt hs.le
  have hmean : 2 * Real.sqrt r * Real.sqrt s ≤ r + s := by
    nlinarith [sq_nonneg (Real.sqrt r - Real.sqrt s)]
  have hroots_sq : (Real.sqrt r * Real.sqrt s) ^ 2 = r * s := by
    rw [mul_pow, hrt, hst]
  have hcoef : 2 * r * s / (r + s) ≤ Real.sqrt r * Real.sqrt s := by
    apply (div_le_iff₀ hrs).mpr
    have h := mul_le_mul_of_nonneg_left hmean
      (mul_nonneg (Real.sqrt_nonneg r) (Real.sqrt_nonneg s))
    nlinarith [hroots_sq]
  calc
    segmentDistance (r • u) (s • v) ≤ dist 0 X := Metric.infDist_le_dist_of_mem hX
    _ = (2 * r * s / (r + s)) * halfAngle u v := by
      rw [dist_zero_left]
      dsimp [X]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk, hnorm]
      dsimp [k]
      ring
    _ ≤ Real.sqrt r * Real.sqrt s * halfAngle u v :=
      mul_le_mul_of_nonneg_right hcoef (halfAngle_nonneg _ _)

lemma segmentDistance_zero_left (A : E3) : segmentDistance 0 A = 0 :=
  Metric.infDist_zero_of_mem (left_mem_segment ℝ 0 A)

lemma segmentDistance_zero_right (A : E3) : segmentDistance A 0 = 0 :=
  Metric.infDist_zero_of_mem (right_mem_segment ℝ A 0)

/-- This elementary two-term bound handles a zero triangle vertex. -/
lemma two_weight_segment_bound (A B : E3) (x y : ℝ) :
    2 * x * y * segmentDistance A B ≤ x ^ 2 * ‖A‖ + y ^ 2 * ‖B‖ := by
  have hA : segmentDistance A B ≤ ‖A‖ := by
    simpa only [dist_zero_left] using
      Metric.infDist_le_dist_of_mem (x := (0 : E3)) (left_mem_segment ℝ A B)
  have hB : segmentDistance A B ≤ ‖B‖ := by
    simpa only [dist_zero_left] using
      Metric.infDist_le_dist_of_mem (x := (0 : E3)) (right_mem_segment ℝ A B)
  have hd : 0 ≤ segmentDistance A B := Metric.infDist_nonneg
  have h1 := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hA)
  have h2 := mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hB)
  have h3 := mul_nonneg hd (sq_nonneg (x - y))
  nlinarith

lemma triangle_zero_barycentric (A B C : E3)
    (hzero : (0 : E3) ∈ triangleHull A B C) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      a • A + b • B + c • C = 0 := by
  let v : Fin 3 → E3 := ![A, B, C]
  have hz : (0 : E3) ∈ convexHull ℝ (v '' Set.univ) := by
    simpa [v, triangleHull] using hzero
  obtain ⟨w, hw, hws, _, hwV⟩ := indexedHull_barycentric v Set.univ hz
  refine ⟨w 0, w 1, w 2, hw 0, hw 1, hw 2, ?_, ?_⟩
  · simpa [Fin.sum_univ_three, add_assoc] using hws
  · simpa [v, Fin.sum_univ_three, add_assoc] using hwV

lemma weighted_radius_sum_pos (a b c r s t : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) : 0 < a * r + b * s + c * t := by
  have h0 := mul_nonneg ha hr.le
  have h1 := mul_nonneg hb hs.le
  have h2 := mul_nonneg hc ht.le
  by_contra h
  have hle : a * r + b * s + c * t ≤ 0 := le_of_not_gt h
  have h0eq : a * r = 0 := by linarith
  have h1eq : b * s = 0 := by linarith
  have h2eq : c * t = 0 := by linarith
  have ha0 := (mul_eq_zero.mp h0eq).resolve_right (ne_of_gt hr)
  have hb0 := (mul_eq_zero.mp h1eq).resolve_right (ne_of_gt hs)
  have hc0 := (mul_eq_zero.mp h2eq).resolve_right (ne_of_gt ht)
  linarith

/-- Classical weighted triangle inequality, with boundary and degenerate
configurations included directly rather than by an approximation argument. -/
theorem weighted_triangle_bound (A B C : E3) (x y z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hzero : (0 : E3) ∈ triangleHull A B C) :
    2 * (x * y * segmentDistance A B +
      x * z * segmentDistance A C + y * z * segmentDistance B C) ≤
      x ^ 2 * ‖A‖ + y ^ 2 * ‖B‖ + z ^ 2 * ‖C‖ := by
  by_cases hA : A = 0
  · subst A
    simpa [segmentDistance_zero_left, mul_assoc] using two_weight_segment_bound B C y z
  by_cases hB : B = 0
  · subst B
    simpa [segmentDistance_zero_left, segmentDistance_zero_right, mul_assoc] using
      two_weight_segment_bound A C x z
  by_cases hC : C = 0
  · subst C
    simpa [segmentDistance_zero_right, mul_assoc] using two_weight_segment_bound A B x y
  obtain ⟨a, b, c, ha, hb, hc, habc, hbal⟩ := triangle_zero_barycentric A B C hzero
  let u := unitVector A
  let v := unitVector B
  let w := unitVector C
  have hu : ‖u‖ = 1 := norm_unitVector A hA
  have hv : ‖v‖ = 1 := norm_unitVector B hB
  have hw : ‖w‖ = 1 := norm_unitVector C hC
  have hr : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hs : 0 < ‖B‖ := norm_pos_iff.mpr hB
  have ht : 0 < ‖C‖ := norm_pos_iff.mpr hC
  have hbal' : (a * ‖A‖) • u + (b * ‖B‖) • v + (c * ‖C‖) • w = 0 := by
    simpa only [u, v, w, mul_smul, radius_smul_unitVector A hA,
      radius_smul_unitVector B hB, radius_smul_unitVector C hC] using hbal
  have hweights := weighted_radius_sum_pos a b c ‖A‖ ‖B‖ ‖C‖ ha hb hc habc hr hs ht
  have hdet := balanced_halfAngle_identity u v w hu hv hw
    (a * ‖A‖) (b * ‖B‖) (c * ‖C‖)
    (mul_nonneg ha hr.le) (mul_nonneg hb hs.le) (mul_nonneg hc ht.le) hweights hbal'
  have hquad := halfAngle_quadratic_nonneg
    (halfAngle u v) (halfAngle u w) (halfAngle v w)
    (x * Real.sqrt ‖A‖) (y * Real.sqrt ‖B‖) (z * Real.sqrt ‖C‖)
    (halfAngle_nonneg _ _) (halfAngle_nonneg _ _) (halfAngle_nonneg _ _) hdet
  have hAB : segmentDistance A B ≤ Real.sqrt ‖A‖ * Real.sqrt ‖B‖ * halfAngle u v := by
    simpa only [u, v, radius_smul_unitVector A hA, radius_smul_unitVector B hB] using
      segmentDistance_le_halfAngle u v ‖A‖ ‖B‖ hu hv hr hs
  have hAC : segmentDistance A C ≤ Real.sqrt ‖A‖ * Real.sqrt ‖C‖ * halfAngle u w := by
    simpa only [u, w, radius_smul_unitVector A hA, radius_smul_unitVector C hC] using
      segmentDistance_le_halfAngle u w ‖A‖ ‖C‖ hu hw hr ht
  have hBC : segmentDistance B C ≤ Real.sqrt ‖B‖ * Real.sqrt ‖C‖ * halfAngle v w := by
    simpa only [v, w, radius_smul_unitVector B hB, radius_smul_unitVector C hC] using
      segmentDistance_le_halfAngle v w ‖B‖ ‖C‖ hv hw hs ht
  have hAB' := mul_le_mul_of_nonneg_left hAB (mul_nonneg hx hy)
  have hAC' := mul_le_mul_of_nonneg_left hAC (mul_nonneg hx hz)
  have hBC' := mul_le_mul_of_nonneg_left hBC (mul_nonneg hy hz)
  have hrx : (x * Real.sqrt ‖A‖) ^ 2 = x ^ 2 * ‖A‖ := by
    rw [mul_pow, Real.sq_sqrt hr.le]
  have hsy : (y * Real.sqrt ‖B‖) ^ 2 = y ^ 2 * ‖B‖ := by
    rw [mul_pow, Real.sq_sqrt hs.le]
  have htz : (z * Real.sqrt ‖C‖) ^ 2 = z ^ 2 * ‖C‖ := by
    rw [mul_pow, Real.sq_sqrt ht.le]
  rw [hrx, hsy, htz] at hquad
  nlinarith only [hquad, hAB', hAC', hBC']

theorem weighted_triangle_special (A B C : E3)
    (hzero : (0 : E3) ∈ triangleHull A B C) :
    2 * segmentDistance A B +
      kappa * (segmentDistance A C + segmentDistance B C) ≤
      ‖A‖ + ‖B‖ + 2 * ‖C‖ := by
  have h := weighted_triangle_bound A B C 1 1 (Real.sqrt 2)
    (by norm_num) (by norm_num) (Real.sqrt_nonneg _) hzero
  rw [sqrt_two_sq] at h
  dsimp [kappa]
  nlinarith

end ShieldsKazarinoff
