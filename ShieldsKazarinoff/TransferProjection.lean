module

public import ShieldsKazarinoff.TransferAlgebra
public import ShieldsKazarinoff.CommonGeometry
public import ShieldsKazarinoff.PlanesCoordinates

/-!
# Projection coordinates and the envelope derivative

A `FaceProjection` records a closest point through its barycentric
coefficients. Transporting that point between configurations controls
the squared-distance remainder, including when some coefficients vanish.
-/

@[expose] public section

noncomputable section

open Set Finset
open scoped BigOperators RealInnerProductSpace Topology

namespace ShieldsKazarinoff

/-- A minimizer over the coefficient simplex of a closed triangular face. -/
structure FaceProjection (V : Config) (i : Fin 4) where
  coeff : Fin 4 → ℝ
  nonneg : ∀ j, 0 ≤ coeff j
  sum_eq_one : (∑ j, coeff j) = 1
  diagonal : coeff i = 0
  minimizes : Metric.infDist 0 (closedFace V i) = ‖∑ j, coeff j • V j‖

namespace FaceProjection

def foot {V : Config} {i : Fin 4} (p : FaceProjection V i) : E3 :=
  ∑ j, p.coeff j • V j

def height {V : Config} {i : Fin 4} (p : FaceProjection V i) : ℝ := ‖p.foot‖

def normal {V : Config} {i : Fin 4} (p : FaceProjection V i) : E3 :=
  p.height⁻¹ • p.foot

lemma foot_mem {V : Config} {i : Fin 4} (p : FaceProjection V i) :
    p.foot ∈ closedFace V i :=
  mem_closedFace_of_barycentric V i p.coeff p.nonneg p.sum_eq_one p.diagonal

lemma height_eq {V : Config} {i : Fin 4} (p : FaceProjection V i) :
    p.height = Metric.infDist 0 (closedFace V i) := p.minimizes.symm

end FaceProjection

theorem exists_faceProjection (V : Config) (i : Fin 4) :
    Nonempty (FaceProjection V i) := by
  obtain ⟨X, hX, hmin⟩ :=
    (isCompact_closedFace V i).exists_infDist_eq_dist (closedFace_nonempty V i) 0
  obtain ⟨q, hq, hqs, hqi, hqX⟩ := closedFace_barycentric hX
  refine ⟨⟨q, hq, hqs, hqi, ?_⟩⟩
  simpa only [hqX, dist_zero_left] using hmin

/-- Projection optimality, expressed without dividing by the distance. -/
theorem closest_point_inner
    {K : Set E3} (hK : Convex ℝ K) {X : E3} (hX : X ∈ K)
    (hmin : Metric.infDist 0 K = ‖X‖) {Y : E3} (hY : Y ∈ K) :
    ‖X‖ ^ 2 ≤ ⟪X, Y⟫ := by
  have hnorm : ‖(0 : E3) - X‖ = ⨅ w : K, ‖(0 : E3) - w‖ := by
    simpa only [Metric.infDist_eq_iInf, dist_zero_left, zero_sub, norm_neg]
      using hmin.symm
  have h := (norm_eq_iInf_iff_real_inner_le_zero hK hX).mp hnorm Y hY
  simp only [zero_sub, inner_neg_left, inner_sub_right,
    real_inner_self_eq_norm_sq] at h
  linarith

theorem closest_point_unique
    {K : Set E3} (hK : Convex ℝ K) {X Y : E3}
    (hX : X ∈ K) (hY : Y ∈ K)
    (hminX : Metric.infDist 0 K = ‖X‖)
    (hminY : Metric.infDist 0 K = ‖Y‖) : X = Y := by
  have h₁ := closest_point_inner hK hX hminX hY
  have h₂ := closest_point_inner hK hY hminY hX
  have hsq := norm_sub_sq_real X Y
  rw [real_inner_comm X Y] at h₂
  have hz : ‖X - Y‖ = 0 := by nlinarith [norm_nonneg (X - Y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- Uniqueness of barycentric coordinates uses affine independence, with
no assumption that the coordinates are strictly positive. -/
theorem barycentric_unique {V : Config} (hV : Nondegenerate V)
    {q r : Fin 4 → ℝ} (hq : (∑ j, q j) = 1) (hr : (∑ j, r j) = 1)
    (hqr : (∑ j, q j • V j) = ∑ j, r j • V j) : q = r := by
  have hs : (∑ j, (q j - r j)) = 0 := by
    rw [Finset.sum_sub_distrib, hq, hr, sub_self]
  have hv : (∑ j, (q j - r j) • V j) = 0 := by
    simp_rw [sub_smul]
    rw [Finset.sum_sub_distrib, hqr, sub_self]
  have hz := (nondegenerate_iff V).mp hV (fun j => q j - r j) hs hv
  funext j
  exact sub_eq_zero.mp (hz j)

namespace FaceProjection

lemma unique_coeff {V : Config} (hV : Nondegenerate V) {i : Fin 4}
    (p q : FaceProjection V i) : p.coeff = q.coeff := by
  have hfoot : p.foot = q.foot :=
    closest_point_unique (convex_convexHull ℝ _) p.foot_mem q.foot_mem
      p.minimizes q.minimizes
  exact barycentric_unique hV p.sum_eq_one q.sum_eq_one hfoot

lemma inner_lower {V : Config} {i : Fin 4} (p : FaceProjection V i)
    {j : Fin 4} (hji : j ≠ i) : p.height ^ 2 ≤ ⟪p.foot, V j⟫ :=
  closest_point_inner (convex_convexHull ℝ _) p.foot_mem p.minimizes
    (vertex_mem_closedFace V hji)

/-- Complementarity follows from nonnegative slacks whose weighted sum is
zero.  Thus it remains valid at edges and vertices of a triangular face. -/
lemma inner_eq_of_pos {V : Config} {i : Fin 4} (p : FaceProjection V i)
    {j : Fin 4} (hj : 0 < p.coeff j) : ⟪p.foot, V j⟫ = p.height ^ 2 := by
  let slack : Fin 4 → ℝ := fun k =>
    p.coeff k * (⟪p.foot, V k⟫ - p.height ^ 2)
  have hnonneg : ∀ k ∈ Finset.univ, 0 ≤ slack k := by
    intro k _
    by_cases hki : k = i
    · subst k
      simp [slack, p.diagonal]
    · exact mul_nonneg (p.nonneg k) (sub_nonneg.mpr (p.inner_lower hki))
  have hsum : (∑ k, slack k) = 0 := by
    dsimp [slack]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_eq_one, one_mul]
    have hinner : (∑ k, p.coeff k * ⟪p.foot, V k⟫) = p.height ^ 2 := by
      simp_rw [← inner_smul_right]
      rw [← inner_sum]
      change ⟪p.foot, p.foot⟫ = ‖p.foot‖ ^ 2
      exact real_inner_self_eq_norm_sq _
    rw [hinner, sub_self]
  have hz : slack j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum j (Finset.mem_univ j)
  dsimp [slack] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (ne_of_gt hj))

lemma normal_norm {V : Config} {i : Fin 4} (p : FaceProjection V i)
    (hp : 0 < p.height) : ‖p.normal‖ = 1 := by
  rw [normal, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
  exact inv_mul_cancel₀ (ne_of_gt hp)

lemma normal_inner_lower {V : Config} {i : Fin 4} (p : FaceProjection V i)
    (hp : 0 < p.height) {j : Fin 4} (hji : j ≠ i) :
    p.height ≤ ⟪p.normal, V j⟫ := by
  rw [normal, real_inner_smul_left, inv_mul_eq_div]
  apply (le_div_iff₀ hp).mpr
  simpa only [pow_two] using p.inner_lower hji

lemma normal_inner_eq_of_pos {V : Config} {i : Fin 4} (p : FaceProjection V i)
    (hp : 0 < p.height) {j : Fin 4} (hj : 0 < p.coeff j) :
    ⟪p.normal, V j⟫ = p.height := by
  rw [normal, real_inner_smul_left, p.inner_eq_of_pos hj]
  field_simp [ne_of_gt hp] <;> ring

/-- A full projection row puts the same closest point on the supporting
plane.  This proof also covers a zero face distance. -/
lemma full_eq_plane {V : Config} {i : Fin 4} (p : FaceProjection V i)
    (hfull : ∀ j, j ≠ i → 0 < p.coeff j) :
    Metric.infDist 0 (closedFace V i) =
      Metric.infDist 0 (supportingPlane V i : Set E3) := by
  have hplane : ∀ Y ∈ (supportingPlane V i : Set E3),
      ⟪p.foot, Y⟫ = p.height ^ 2 := by
    intro Y hY
    refine affineSpan_induction (p := fun X => ⟪p.foot, X⟫ = p.height ^ 2) hY ?_ ?_
    · rintro X ⟨j, hji, rfl⟩
      exact p.inner_eq_of_pos (hfull j hji)
    · intro c u v w hu hv hw
      change ⟪p.foot, c • (u - v) + w⟫ = p.height ^ 2
      rw [inner_add_right, inner_smul_right, inner_sub_right, hu, hv, hw]
      ring
  have hmem : p.foot ∈ (supportingPlane V i : Set E3) :=
    closedFace_subset_supportingPlane V i p.foot_mem
  have hlower : p.height ≤ Metric.infDist 0 (supportingPlane V i : Set E3) := by
    apply (Metric.le_infDist ⟨p.foot, hmem⟩).mpr
    intro Y hY
    rw [dist_zero_left]
    have h := norm_sub_sq_real Y p.foot
    rw [real_inner_comm p.foot Y, hplane Y hY] at h
    change ‖p.foot‖ ≤ ‖Y‖
    dsimp [height] at h
    nlinarith [sq_nonneg ‖Y - p.foot‖, norm_nonneg Y, norm_nonneg p.foot]
  have hupper := Metric.infDist_le_dist_of_mem (x := (0 : E3)) hmem
  rw [dist_zero_left] at hupper
  rw [p.minimizes]
  exact le_antisymm hlower hupper

end FaceProjection

/-- Linear map taking a vertex perturbation to the perturbation of a fixed
barycentric combination. -/
def coefficientVariation (q : Fin 4 → ℝ) : Config →L[ℝ] E3 :=
  ∑ j, q j • ContinuousLinearMap.proj j

@[simp] lemma coefficientVariation_apply (q : Fin 4 → ℝ) (W : Config) :
    coefficientVariation q W = ∑ j, q j • W j := by
  simp [coefficientVariation]

def faceVariation {V : Config} {i : Fin 4} (p : FaceProjection V i) :
    Config →L[ℝ] ℝ :=
  (innerSL ℝ p.normal).comp (coefficientVariation p.coeff)

@[simp] lemma faceVariation_apply {V : Config} {i : Fin 4}
    (p : FaceProjection V i) (W : Config) :
    faceVariation p W = ∑ j, p.coeff j * ⟪p.normal, W j⟫ := by
  simp [faceVariation, inner_sum, inner_smul_right]

lemma norm_coefficientVariation_le (q : Fin 4 → ℝ) (W : Config) :
    ‖coefficientVariation q W‖ ≤ (∑ j, |q j|) * ‖W‖ := by
  rw [coefficientVariation_apply, Finset.sum_mul]
  calc
    _ ≤ ∑ j, ‖q j • W j‖ := norm_sum_le _ _
    _ ≤ ∑ j, |q j| * ‖W‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm W j) (abs_nonneg _)

lemma norm_convexVariation_le (q : Fin 4 → ℝ) (hq : ∀ j, 0 ≤ q j)
    (hs : (∑ j, q j) = 1) (W : Config) :
    ‖coefficientVariation q W‖ ≤ ‖W‖ := by
  have habs : (∑ j, |q j|) = 1 := by
    calc
      _ = ∑ j, q j := Finset.sum_congr rfl (fun j _ => abs_of_nonneg (hq j))
      _ = 1 := hs
  simpa only [habs, one_mul] using norm_coefficientVariation_le q W

def chosenFaceProjection (W : Config) (i : Fin 4) : FaceProjection W i :=
  Classical.choice (exists_faceProjection W i)

/-- Transport the minimizing coefficients at W back to the fixed face at V. -/
def carriedFoot (V W : Config) (i : Fin 4) : E3 :=
  coefficientVariation (chosenFaceProjection W i).coeff V

lemma carriedFoot_mem (V W : Config) (i : Fin 4) :
    carriedFoot V W i ∈ closedFace V i := by
  let q := chosenFaceProjection W i
  exact mem_closedFace_of_barycentric V i q.coeff q.nonneg q.sum_eq_one q.diagonal

/-- The transported foot approaches the original foot at a square-root
rate. This estimate needs no differentiability of the minimizing coefficients. -/
lemma carriedFoot_dist_bound {V : Config} {i : Fin 4} (p : FaceProjection V i)
    (W : Config) :
    ‖carriedFoot V W i - p.foot‖ ≤
      Real.sqrt (4 * p.height * ‖W - V‖ + 4 * ‖W - V‖ ^ 2) := by
  let q := chosenFaceProjection W i
  let Y := carriedFoot V W i
  let δ := ‖W - V‖
  have hδ : 0 ≤ δ := norm_nonneg _
  have hYmem : Y ∈ closedFace V i := carriedFoot_mem V W i
  have hfixedmem : coefficientVariation p.coeff W ∈ closedFace W i :=
    mem_closedFace_of_barycentric W i p.coeff p.nonneg p.sum_eq_one p.diagonal
  have hqnorm : ‖q.foot‖ ≤ p.height + δ := by
    have hm := Metric.infDist_le_dist_of_mem (x := (0 : E3)) hfixedmem
    rw [dist_zero_left, ← q.height_eq] at hm
    have heq : coefficientVariation p.coeff W =
        p.foot + coefficientVariation p.coeff (W - V) := by
      rw [map_sub]
      change coefficientVariation p.coeff W =
        coefficientVariation p.coeff V +
          (coefficientVariation p.coeff W - coefficientVariation p.coeff V)
      abel
    have hnorm := norm_add_le p.foot (coefficientVariation p.coeff (W - V))
    have hdisp := norm_convexVariation_le p.coeff p.nonneg p.sum_eq_one (W - V)
    rw [heq] at hm
    dsimp [FaceProjection.height] at hm ⊢
    linarith
  have hmove : ‖Y - q.foot‖ ≤ δ := by
    have h := convex_combination_dist_le V W q.coeff q.nonneg q.sum_eq_one
    simpa only [dist_eq_norm, norm_sub_rev, Y, carriedFoot,
      coefficientVariation_apply, FaceProjection.foot, q, δ] using h
  have hYnorm : ‖Y‖ ≤ p.height + 2 * δ := by
    have htri : ‖Y‖ ≤ ‖Y - q.foot‖ + ‖q.foot‖ := by
      simpa using norm_add_le (Y - q.foot) q.foot
    linarith
  have hinner := closest_point_inner (convex_convexHull ℝ _) p.foot_mem
    p.minimizes hYmem
  have hsq := norm_sub_sq_real Y p.foot
  rw [real_inner_comm p.foot Y] at hsq
  have hYsq : ‖Y‖ ^ 2 ≤ (p.height + 2 * δ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hYnorm)
      (show 0 ≤ p.height + 2 * δ + ‖Y‖ by
        exact add_nonneg (add_nonneg (norm_nonneg _) (by positivity)) (norm_nonneg _))]
  apply Real.le_sqrt_of_sq_le
  change ‖Y - p.foot‖ ^ 2 ≤ 4 * p.height * δ + 4 * δ ^ 2
  dsimp [FaceProjection.height] at hYsq ⊢
  nlinarith

lemma carriedFoot_tendsto {V : Config} {i : Fin 4} (p : FaceProjection V i) :
    Filter.Tendsto (fun W => carriedFoot V W i) (𝓝 V) (𝓝 p.foot) := by
  have hb : Continuous (fun W : Config =>
      Real.sqrt (4 * p.height * ‖W - V‖ + 4 * ‖W - V‖ ^ 2)) := by fun_prop
  have hb0 : Filter.Tendsto (fun W : Config =>
      Real.sqrt (4 * p.height * ‖W - V‖ + 4 * ‖W - V‖ ^ 2)) (𝓝 V) (𝓝 0) := by
    simpa using (hb.continuousAt (x := V)).tendsto
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun W => norm_nonneg _) (carriedFoot_dist_bound p) hb0

lemma tetraCoord_combination (V : Config) (hV : Nondegenerate V)
    (q : Fin 4 → ℝ) (hs : (∑ k, q k) = 1) (j : Fin 4) :
    tetraCoord V hV j (coefficientVariation q V) = q j := by
  have hvertex (k : Fin 4) : tetraCoord V hV j (V k) = if k = j then 1 else 0 := by
    by_cases hk : k = j
    · subst k
      simp
    · simp [hk, tetraCoord_vertex_other V hV j k hk]
  calc
    _ = ∑ k, q k * tetraCoord V hV j (V k) := by
      have hcoord (X : E3) :
          tetraCoord V hV j X = ⟪coordGradient V hV j, X⟫ + tetraCoord V hV j 0 :=
        tetraCoord_decomposition V hV j X
      rw [hcoord (coefficientVariation q V), coefficientVariation_apply, inner_sum]
      simp only [fun k => hcoord (V k), real_inner_smul_right, mul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul]
    _ = q j := by simp [hvertex]

/-- Affine independence turns convergence of the transported point into
convergence of every minimizing coefficient, including zero coefficients. -/
lemma chosenFaceProjection_coeff_tendsto {V : Config} (hV : Nondegenerate V)
    {i : Fin 4} (p : FaceProjection V i) (j : Fin 4) :
    Filter.Tendsto (fun W => (chosenFaceProjection W i).coeff j)
      (𝓝 V) (𝓝 (p.coeff j)) := by
  have hfun : (tetraCoord V hV j : E3 → ℝ) =
      (fun X => ⟪coordGradient V hV j, X⟫ + tetraCoord V hV j 0) := by
    funext X
    exact tetraCoord_decomposition V hV j X
  have hc : Continuous (tetraCoord V hV j) := by rw [hfun]; fun_prop
  have ht := hc.continuousAt.tendsto.comp (carriedFoot_tendsto p)
  have heq : (fun W => tetraCoord V hV j (carriedFoot V W i)) =
      (fun W => (chosenFaceProjection W i).coeff j) := by
    funext W
    exact tetraCoord_combination V hV _ (chosenFaceProjection W i).sum_eq_one j
  have hep : tetraCoord V hV j p.foot = p.coeff j :=
    tetraCoord_combination V hV p.coeff p.sum_eq_one j
  change Filter.Tendsto (fun W => tetraCoord V hV j (carriedFoot V W i))
    (𝓝 V) (𝓝 (tetraCoord V hV j p.foot)) at ht
  rwa [heq, hep] at ht

/-- The two minimizer comparisons bound the squared-distance remainder
by a vanishing factor times the vertex perturbation norm. -/
lemma face_square_remainder_bound {V : Config} {i : Fin 4}
    (p : FaceProjection V i) (W : Config) :
    |Metric.infDist 0 (closedFace W i) ^ 2 - p.height ^ 2 -
        2 * ⟪p.foot, coefficientVariation p.coeff (W - V)⟫| ≤
      (‖W - V‖ + 2 * p.height *
        ∑ j, |(chosenFaceProjection W i).coeff j - p.coeff j|) * ‖W - V‖ := by
  let q := chosenFaceProjection W i
  let D := W - V
  let δ := ‖D‖
  let Y := coefficientVariation q.coeff V
  let A := coefficientVariation q.coeff D
  let B := coefficientVariation p.coeff D
  let S := ∑ j, |q.coeff j - p.coeff j|
  let R := Metric.infDist 0 (closedFace W i) ^ 2 - p.height ^ 2 - 2 * ⟪p.foot, B⟫
  have hδ : 0 ≤ δ := norm_nonneg _
  have hS : 0 ≤ S := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have hh : 0 ≤ p.height := norm_nonneg _
  have hqfoot : q.foot = Y + A := by
    change coefficientVariation q.coeff W =
      coefficientVariation q.coeff V + coefficientVariation q.coeff (W - V)
    rw [map_sub]
    abel
  have hpfoot : coefficientVariation p.coeff W = p.foot + B := by
    change coefficientVariation p.coeff W =
      coefficientVariation p.coeff V + coefficientVariation p.coeff (W - V)
    rw [map_sub]
    abel
  have hB : ‖B‖ ≤ δ := norm_convexVariation_le p.coeff p.nonneg p.sum_eq_one D
  have hupper : R ≤ δ ^ 2 := by
    have hmem : coefficientVariation p.coeff W ∈ closedFace W i :=
      mem_closedFace_of_barycentric W i p.coeff p.nonneg p.sum_eq_one p.diagonal
    have hm := Metric.infDist_le_dist_of_mem (x := (0 : E3)) hmem
    rw [dist_zero_left, hpfoot] at hm
    have hn := Metric.infDist_nonneg (x := (0 : E3)) (s := closedFace W i)
    have hs := norm_add_sq_real p.foot B
    have hsq : Metric.infDist 0 (closedFace W i) ^ 2 ≤ ‖p.foot + B‖ ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hm) (add_nonneg (norm_nonneg (p.foot + B)) hn)]
    have hBsq : ‖B‖ ^ 2 ≤ δ ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hB) (add_nonneg hδ (norm_nonneg B))]
    dsimp [R, FaceProjection.height]
    nlinarith
  have hAB : A - B = coefficientVariation (fun j => q.coeff j - p.coeff j) D := by
    simp only [A, B, coefficientVariation_apply, sub_smul, Finset.sum_sub_distrib]
  have hnormAB : ‖A - B‖ ≤ S * δ := by
    rw [hAB]
    exact norm_coefficientVariation_le _ D
  have hinner := closest_point_inner (convex_convexHull ℝ _) p.foot_mem p.minimizes
    (carriedFoot_mem V W i)
  change p.height ^ 2 ≤ ⟪p.foot, Y⟫ at hinner
  have hnormsq := norm_sub_sq_real (Y + A) p.foot
  rw [inner_add_left, real_inner_comm p.foot Y, real_inner_comm p.foot A] at hnormsq
  have hproj : p.height ^ 2 + 2 * ⟪p.foot, A⟫ ≤ ‖q.foot‖ ^ 2 := by
    rw [hqfoot]
    dsimp [FaceProjection.height] at hinner ⊢
    nlinarith [sq_nonneg ‖Y + A - p.foot‖]
  have hCS := abs_real_inner_le_norm p.foot (A - B)
  have hcross : -p.height * S * δ ≤ ⟪p.foot, A - B⟫ := by
    have hmul := mul_le_mul_of_nonneg_left hnormAB hh
    have habs := (abs_le.mp (hCS.trans hmul)).1
    dsimp [FaceProjection.height] at habs ⊢
    nlinarith
  have hlower : -(2 * p.height * S * δ) ≤ R := by
    rw [inner_sub_right] at hcross
    dsimp [R]
    rw [q.minimizes]
    change -(2 * p.height * S * δ) ≤ ‖q.foot‖ ^ 2 - p.height ^ 2 - 2 * ⟪p.foot, B⟫
    simp only [FaceProjection.height] at hcross
    unfold FaceProjection.height at hproj ⊢
    linarith
  change |R| ≤ (δ + 2 * p.height * S) * δ
  apply abs_le.mpr
  constructor
  · nlinarith [sq_nonneg δ]
  · have hmul := mul_nonneg (mul_nonneg hh hS) hδ
    nlinarith

lemma face_square_hasFDerivAt {V : Config} (hV : Nondegenerate V)
    {i : Fin 4} (p : FaceProjection V i) :
    HasFDerivAt (fun W : Config => Metric.infDist 0 (closedFace W i) ^ 2)
      ((2 : ℝ) • (innerSL ℝ p.foot).comp (coefficientVariation p.coeff)) V := by
  let C : Config → ℝ := fun W => ‖W - V‖ + 2 * p.height *
    ∑ j, |(chosenFaceProjection W i).coeff j - p.coeff j|
  have hcoeff (j : Fin 4) : Filter.Tendsto
      (fun W => |(chosenFaceProjection W i).coeff j - p.coeff j|) (𝓝 V) (𝓝 0) := by
    simpa using ((chosenFaceProjection_coeff_tendsto hV p j).sub
      (tendsto_const_nhds (x := p.coeff j))).abs
  have hnorm : Filter.Tendsto (fun W : Config => ‖W - V‖) (𝓝 V) (𝓝 0) := by
    have hcont : Continuous (fun W : Config => ‖W - V‖) := by fun_prop
    simpa using (hcont.continuousAt (x := V)).tendsto
  have hC : Filter.Tendsto C (𝓝 V) (𝓝 0) := by
    have hs := tendsto_finsetSum Finset.univ (fun j _ => hcoeff j)
    simpa [C] using hnorm.add (tendsto_const_nhds.mul hs)
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [hC.eventually_lt_const hε] with W hW
  have hb := face_square_remainder_bound p W
  have h := hb.trans (mul_le_mul_of_nonneg_right hW.le (norm_nonneg (W - V)))
  simpa only [Real.norm_eq_abs, ← p.height_eq, FaceProjection.height,
    smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul, C] using h

/-- Exact derivative of a closed-face distance, including vanishing
barycentric coefficients. All hypotheses concern the actual nearest point. -/
theorem face_infDist_hasFDerivAt {V : Config} (hV : Nondegenerate V)
    {i : Fin 4} (p : FaceProjection V i) (hp : 0 < p.height) :
    HasFDerivAt (fun W : Config => Metric.infDist 0 (closedFace W i))
      (faceVariation p) V := by
  have hsq := face_square_hasFDerivAt hV p
  have hpos : 0 < Metric.infDist 0 (closedFace V i) := by rwa [← p.height_eq]
  have hs := hsq.sqrt (ne_of_gt (sq_pos_of_pos hpos))
  have heq : (fun W : Config => Real.sqrt (Metric.infDist 0 (closedFace W i) ^ 2)) =
      (fun W : Config => Metric.infDist 0 (closedFace W i)) := by
    funext W
    exact Real.sqrt_sq (Metric.infDist_nonneg)
  rw [heq] at hs
  apply hs.congr_fderiv
  ext W
  simp only [← p.height_eq, Real.sqrt_sq hp.le, smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
    faceVariation, FaceProjection.normal, real_inner_smul_left]
  field_simp [ne_of_gt hp]

end ShieldsKazarinoff
