module

public import ShieldsKazarinoff.MedianBalance

/-! # Harmonic convex combinations for actual closed faces

The estimate uses inverse radii as weights. If a vertex coincides with the
reference point, the face distance is zero.
-/

@[expose] public section

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.Median
open FiniteGeometry

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [Fintype ι] [DecidableEq ι] in
lemma inverse_sum_le_mean (S : Finset ι) (hS : S.Nonempty) (r : ι → ℝ)
    (hr : ∀ i ∈ S, 0 < r i) :
    (∑ i ∈ S, (r i)⁻¹)⁻¹ ≤ (∑ i ∈ S, r i) / (S.card : ℝ) ^ 2 := by
  have hR : 0 < ∑ i ∈ S, r i := Finset.sum_pos hr hS
  have hD : 0 < ∑ i ∈ S, (r i)⁻¹ :=
    Finset.sum_pos (fun i hi => inv_pos.mpr (hr i hi)) hS
  have hm : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have hc := Finset.sq_sum_div_le_sum_sq_div S (fun _ => (1 : ℝ)) hr
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_pow, one_div] at hc
  have hprod : (S.card : ℝ) ^ 2 ≤ (∑ i ∈ S, r i) * ∑ i ∈ S, (r i)⁻¹ := by
    have h := (div_le_iff₀ hR).mp hc
    simpa only [mul_comm] using h
  apply (le_div_iff₀ (sq_pos_of_pos hm)).mpr
  have h := mul_le_mul_of_nonneg_right hprod (inv_pos.mpr hD).le
  simpa only [mul_assoc, mul_inv_cancel₀ (ne_of_gt hD), mul_one, mul_comm] using h

lemma harmonic_face_bound_zero (V : ι → E) (d : BalancedDirections V 0)
    (S : Finset ι) (hS : S.Nonempty) :
    faceDistance V 0 S ≤
      ((∑ i ∈ S, ‖V i‖) / (S.card : ℝ) ^ 2) * ‖∑ i ∈ S, d.direction i‖ := by
  classical
  by_cases hz : ∃ i ∈ S, V i = 0
  · obtain ⟨i, hi, hVi⟩ := hz
    have hzero : faceDistance V 0 S = 0 := by
      apply Metric.infDist_zero_of_mem
      simpa [hVi] using vertex_mem_indexedFace V hi
    rw [hzero]
    positivity
  · have hr : ∀ i ∈ S, 0 < ‖V i‖ := by
      intro i hi
      exact norm_pos_iff.mpr (fun h => hz ⟨i, hi, h⟩)
    let D : ℝ := ∑ i ∈ S, ‖V i‖⁻¹
    have hD : 0 < D := Finset.sum_pos (fun i hi => inv_pos.mpr (hr i hi)) hS
    let w : ι → ℝ := fun i => ‖V i‖⁻¹ / D
    have hw : ∀ i ∈ S, 0 ≤ w i := by intro i hi; exact (div_pos (inv_pos.mpr (hr i hi)) hD).le
    have hws : (∑ i ∈ S, w i) = 1 := by
      dsimp [w]
      rw [← Finset.sum_div]
      change D / D = 1
      exact div_self (ne_of_gt hD)
    have hXmem := mem_indexedFace_of_weights V S w hw hws
    have hunit (i : ι) (hi : i ∈ S) : ‖V i‖⁻¹ • V i = d.direction i := by
      have h := d.radial i
      simp only [sub_zero] at h
      calc
        _ = ‖V i‖⁻¹ • (‖V i‖ • d.direction i) :=
          congrArg (fun X => ‖V i‖⁻¹ • X) h.symm
        _ = _ := by rw [smul_smul, inv_mul_cancel₀ (ne_of_gt (hr i hi)), one_smul]
    have hX : (∑ i ∈ S, w i • V i) = D⁻¹ • ∑ i ∈ S, d.direction i := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← hunit i hi, smul_smul]
      dsimp [w]
      congr 1
      ring
    have hdist : faceDistance V 0 S ≤ D⁻¹ * ‖∑ i ∈ S, d.direction i‖ := by
      have h := Metric.infDist_le_dist_of_mem (x := (0 : E)) hXmem
      rw [dist_zero_left, hX, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hD)] at h
      exact h
    exact hdist.trans (mul_le_mul_of_nonneg_right
      (inverse_sum_le_mean S hS (fun i => ‖V i‖) hr) (norm_nonneg _))

theorem harmonic_face_bound (V : ι → E) (P : E) (d : BalancedDirections V P)
    (S : Finset ι) (hS : S.Nonempty) :
    faceDistance V P S ≤
      ((∑ i ∈ S, ‖V i - P‖) / (S.card : ℝ) ^ 2) * ‖∑ i ∈ S, d.direction i‖ := by
  have h := harmonic_face_bound_zero (FiniteGeometry.translate V P) d.atZero S hS
  simpa only [faceDistance_translate, FiniteGeometry.translate, BalancedDirections.atZero] using h

end ShieldsKazarinoff.Median
