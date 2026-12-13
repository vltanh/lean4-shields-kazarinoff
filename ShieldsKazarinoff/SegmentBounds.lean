module

public import ShieldsKazarinoff.FinitePairs
public import ShieldsKazarinoff.AngularBasic

/-!
# Distances to closed segments

Endpoints, midpoints, and angle-bisector points serve as distance witnesses.
-/

@[expose] public section

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.FiniteGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def segmentDistance0 (A B : E) : ℝ := Metric.infDist 0 (segment ℝ A B)

lemma segmentDistance0_symm (A B : E) : segmentDistance0 A B = segmentDistance0 B A := by
  unfold segmentDistance0
  rw [segment_symm]

lemma segmentDistance0_nonneg (A B : E) : 0 ≤ segmentDistance0 A B :=
  Metric.infDist_nonneg

lemma segmentDistance0_le_left (A B : E) : segmentDistance0 A B ≤ ‖A‖ := by
  simpa only [segmentDistance0, dist_zero_left] using
    Metric.infDist_le_dist_of_mem (x := (0 : E)) (left_mem_segment ℝ A B)

lemma segmentDistance0_le_right (A B : E) : segmentDistance0 A B ≤ ‖B‖ := by
  simpa only [segmentDistance0, dist_zero_left] using
    Metric.infDist_le_dist_of_mem (x := (0 : E)) (right_mem_segment ℝ A B)

@[simp] lemma segmentDistance0_zero_left (A : E) : segmentDistance0 0 A = 0 :=
  Metric.infDist_zero_of_mem (left_mem_segment ℝ 0 A)

@[simp] lemma segmentDistance0_zero_right (A : E) : segmentDistance0 A 0 = 0 :=
  Metric.infDist_zero_of_mem (right_mem_segment ℝ A 0)

lemma segmentDistance0_weighted (A B : E) (x y : ℝ) :
    2 * x * y * segmentDistance0 A B ≤ x ^ 2 * ‖A‖ + y ^ 2 * ‖B‖ := by
  have hA := segmentDistance0_le_left A B
  have hB := segmentDistance0_le_right A B
  have hd := segmentDistance0_nonneg A B
  have h1 := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hA)
  have h2 := mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hB)
  have h3 := mul_nonneg hd (sq_nonneg (x - y))
  nlinarith

lemma segmentDistance0_lt_average (A B : E) (hAB : A ≠ B) :
    segmentDistance0 A B < (‖A‖ + ‖B‖) / 2 := by
  have hA := segmentDistance0_le_left A B
  have hB := segmentDistance0_le_right A B
  by_cases hr : ‖A‖ = ‖B‖
  · let M : E := (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B
    have hM : M ∈ segment ℝ A B :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hdM : segmentDistance0 A B ≤ ‖M‖ := by
      simpa only [segmentDistance0, dist_zero_left] using
        Metric.infDist_le_dist_of_mem (x := (0 : E)) hM
    have hMsq : 4 * ‖M‖ ^ 2 = ‖A + B‖ ^ 2 := by
      dsimp [M]
      rw [← smul_add, norm_smul]
      norm_num
      ring
    have hadd := norm_add_sq_real A B
    have hsub := norm_sub_sq_real A B
    have hdiff : 0 < ‖A - B‖ ^ 2 := sq_pos_of_pos
      (norm_pos_iff.mpr (sub_ne_zero.mpr hAB))
    have hMlt : ‖M‖ < ‖A‖ := by
      nlinarith [norm_nonneg M, norm_nonneg A]
    linarith
  · by_contra hbad
    apply hr
    linarith [le_of_not_gt hbad]

def direction (A : E) : E := ‖A‖⁻¹ • A

lemma direction_norm (A : E) (hA : A ≠ 0) : ‖direction A‖ = 1 := by
  have hr := norm_pos_iff.mpr hA
  rw [direction, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
    inv_mul_cancel₀ (ne_of_gt hr)]

lemma radius_direction (A : E) : ‖A‖ • direction A = A := by
  by_cases hA : A = 0
  · simp [hA, direction]
  · rw [direction, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hA), one_smul]

lemma segmentDistance0_bisector (u v : E) (r s : ℝ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hr : 0 < r) (hs : 0 < s) :
    segmentDistance0 (r • u) (s • v) ≤
      (2 * r * s / (r + s)) * Angular.cosine u v := by
  have hrs := add_pos hr hs
  let k : ℝ := r * s / (r + s)
  let X : E := k • (u + v)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hw : s / (r + s) + r / (r + s) = 1 := by
    field_simp [ne_of_gt hrs]
    ring
  have hX : X ∈ segment ℝ (r • u) (s • v) := by
    refine ⟨s / (r + s), r / (r + s), by positivity, by positivity, hw, ?_⟩
    simp only [smul_smul]
    have h1 : s / (r + s) * r = k := by dsimp [k]; ring
    have h2 : r / (r + s) * s = k := by dsimp [k]; ring
    rw [h1, h2, ← smul_add]
  calc
    segmentDistance0 (r • u) (s • v) ≤ dist 0 X := Metric.infDist_le_dist_of_mem hX
    _ = (2 * r * s / (r + s)) * Angular.cosine u v := by
      rw [dist_zero_left]
      dsimp [X]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk,
        Angular.cosine_eq_half_norm u v hu hv]
      dsimp [k]
      ring

lemma harmonic_le_geometric (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    2 * r * s / (r + s) ≤ Real.sqrt r * Real.sqrt s := by
  have hmean : 2 * Real.sqrt r * Real.sqrt s ≤ r + s := by
    nlinarith [Real.sq_sqrt hr.le, Real.sq_sqrt hs.le,
      sq_nonneg (Real.sqrt r - Real.sqrt s)]
  have hprod : (Real.sqrt r * Real.sqrt s) ^ 2 = r * s := by
    rw [mul_pow, Real.sq_sqrt hr.le, Real.sq_sqrt hs.le]
  apply (div_le_iff₀ (add_pos hr hs)).mpr
  have hh := mul_le_mul_of_nonneg_left hmean
    (mul_nonneg (Real.sqrt_nonneg r) (Real.sqrt_nonneg s))
  nlinarith

lemma segmentDistance0_le_angular (A B : E) (hA : A ≠ 0) (hB : B ≠ 0) :
    segmentDistance0 A B ≤ Real.sqrt ‖A‖ * Real.sqrt ‖B‖ *
      Angular.cosine (direction A) (direction B) := by
  have hh := segmentDistance0_bisector (direction A) (direction B) ‖A‖ ‖B‖
    (direction_norm A hA) (direction_norm B hB)
    (norm_pos_iff.mpr hA) (norm_pos_iff.mpr hB)
  rw [radius_direction, radius_direction] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (harmonic_le_geometric ‖A‖ ‖B‖ (norm_pos_iff.mpr hA) (norm_pos_iff.mpr hB))
    (Angular.cosine_nonneg _ _))

lemma segmentDistance0_lt_angular_of_direction_eq (A B : E)
    (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A ≠ B)
    (hdir : direction A = direction B) :
    segmentDistance0 A B < Real.sqrt ‖A‖ * Real.sqrt ‖B‖ *
      Angular.cosine (direction A) (direction B) := by
  have hr := norm_pos_iff.mpr hA
  have hs := norm_pos_iff.mpr hB
  have hne : ‖A‖ ≠ ‖B‖ := by
    intro heq
    apply hAB
    calc
      A = ‖A‖ • direction A := (radius_direction A).symm
      _ = ‖B‖ • direction B := by rw [heq, hdir]
      _ = B := radius_direction B
  rw [← hdir, Angular.cosine_self _ (direction_norm A hA), mul_one]
  have hprod : (Real.sqrt ‖A‖ * Real.sqrt ‖B‖) ^ 2 = ‖A‖ * ‖B‖ := by
    rw [mul_pow, Real.sq_sqrt hr.le, Real.sq_sqrt hs.le]
  have hp : 0 < Real.sqrt ‖A‖ * Real.sqrt ‖B‖ :=
    mul_pos (Real.sqrt_pos.mpr hr) (Real.sqrt_pos.mpr hs)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsq := mul_lt_mul_of_pos_left hlt hr
    have hroot : ‖A‖ < Real.sqrt ‖A‖ * Real.sqrt ‖B‖ := by nlinarith
    exact (segmentDistance0_le_left A B).trans_lt hroot
  · have hsq := mul_lt_mul_of_pos_right hgt hs
    have hroot : ‖B‖ < Real.sqrt ‖A‖ * Real.sqrt ‖B‖ := by nlinarith
    exact (segmentDistance0_le_right A B).trans_lt hroot

variable [FiniteDimensional ℝ E]

lemma directions_enclosing {N : ℕ} (V : Fin N → E)
    (hV : ∀ i, V i ≠ 0) (hP : Encloses V 0) :
    Angular.Enclosing (fun i => direction (V i)) := by
  obtain ⟨w, hw, hws, hwV⟩ := (encloses_iff_weights V 0).mp hP
  let R : ℝ := ∑ i, w i * ‖V i‖
  have hR : 0 < R := by
    have hp : 0 < ∑ i, w i := by rw [hws]; norm_num
    obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => hw j)).mp hp
    exact (Finset.sum_pos_iff_of_nonneg
      (fun j _ => mul_nonneg (hw j) (norm_nonneg _))).mpr
      ⟨i, mem_univ i, mul_pos hi (norm_pos_iff.mpr (hV i))⟩
  refine ⟨fun i => w i * ‖V i‖ / R, ?_, ?_, ?_⟩
  · intro i
    exact div_nonneg (mul_nonneg (hw i) (norm_nonneg _)) hR.le
  · rw [← Finset.sum_div]
    exact div_self (ne_of_gt hR)
  · have hid (i : Fin N) : (w i * ‖V i‖ / R) • direction (V i) =
        R⁻¹ • (w i • V i) := by
      rw [direction, smul_smul, smul_smul]
      congr 1
      field_simp [ne_of_gt hR, norm_ne_zero_iff.mpr (hV i)]
    simp_rw [hid]
    rw [← Finset.smul_sum, hwV, smul_zero]

end ShieldsKazarinoff.FiniteGeometry
