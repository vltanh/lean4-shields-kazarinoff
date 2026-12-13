import ShieldsKazarinoff.ShieldsVertexEdge
import ShieldsKazarinoff.Sharpness

/-!
# Sharpness of Shields' vertex–edge coefficient

Three vertices collapse toward `(0,0,1)` while the fourth approaches the
origin from below. The observation point remains strictly interior. Three
horizontal edges each have distance at least one, while the vertex sum
tends to three. Explicit inequalities replace any limiting computation.
Uncompiled source draft.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff
open FiniteGeometry

def shieldsSharpConfig (ε : ℝ) : Config :=
  ![vec3 ε 0 1, vec3 0 ε 1, vec3 (-ε) (-ε) 1, vec3 0 0 (-ε)]

lemma shieldsSharpConfig_nondegenerate (ε : ℝ) (hε : 0 < ε) :
    Nondegenerate (shieldsSharpConfig ε) := by
  rw [nondegenerate_iff]
  intro w hw hv i
  have h0 := congrArg (fun X : E3 => X 0) hv
  have h1 := congrArg (fun X : E3 => X 1) hv
  have h2 := congrArg (fun X : E3 => X 2) hv
  simp [shieldsSharpConfig, vec3, Fin.sum_univ_four] at hw h0 h1 h2
  have h02 : w 0 = w 2 := by
    have hh : ε * (w 0 - w 2) = 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (ne_of_gt hε))
  have h12 : w 1 = w 2 := by
    have hh : ε * (w 1 - w 2) = 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (ne_of_gt hε))
  have h3 : w 3 = 0 := by
    have hh : (1 + ε) * w 3 = 0 := by nlinarith
    exact (mul_eq_zero.mp hh).resolve_left (ne_of_gt (by linarith))
  have h2' : w 2 = 0 := by linarith
  have h0' : w 0 = 0 := by linarith
  have h1' : w 1 = 0 := by linarith
  fin_cases i <;> assumption

def shieldsSharpWeights (ε : ℝ) (X : E3) : Fin 4 → ℝ :=
  let s := (ε + X 2) / (1 + ε)
  let w := (s - (X 0 + X 1) / ε) / 3
  ![w + X 0 / ε, w + X 1 / ε, w, (1 - X 2) / (1 + ε)]

lemma shieldsSharpWeights_sum (ε : ℝ) (hε : 0 < ε) (X : E3) :
    (∑ i, shieldsSharpWeights ε X i) = 1 := by
  simp only [shieldsSharpWeights, Fin.sum_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  field_simp [ne_of_gt hε, ne_of_gt (show 0 < 1 + ε by linarith)]
  ring

lemma shieldsSharpWeights_combination (ε : ℝ) (hε : 0 < ε) (X : E3) :
    (∑ i, shieldsSharpWeights ε X i • shieldsSharpConfig ε i) = X := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [shieldsSharpWeights, shieldsSharpConfig, vec3, Fin.sum_univ_four]
  all_goals field_simp [ne_of_gt hε, ne_of_gt (show 0 < 1 + ε by linarith)] <;> ring

lemma shieldsSharpWeights_continuous (ε : ℝ) (i : Fin 4) :
    Continuous (fun X : E3 => shieldsSharpWeights ε X i) := by
  fin_cases i <;> dsimp [shieldsSharpWeights] <;> fun_prop

lemma shieldsSharp_zero_interior (ε : ℝ) (hε : 0 < ε) :
    (0 : E3) ∈ interior (carrier (shieldsSharpConfig ε)) := by
  let U : Set E3 := {X | ∀ i, 0 < shieldsSharpWeights ε X i}
  have hopen : IsOpen U := by
    have hU : U = ⋂ i : Fin 4, {X : E3 | 0 < shieldsSharpWeights ε X i} := by
      ext X
      simp [U]
    rw [hU]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (shieldsSharpWeights_continuous ε i)
  have hsub : U ⊆ carrier (shieldsSharpConfig ε) := by
    intro X hX
    rw [← shieldsSharpWeights_combination ε hε X]
    exact mem_carrier_of_barycentric (shieldsSharpConfig ε) (shieldsSharpWeights ε X)
      (fun i => (hX i).le) (shieldsSharpWeights_sum ε hε X)
  apply interior_maximal hsub hopen
  intro i
  fin_cases i <;> simp [shieldsSharpWeights] <;> positivity

lemma horizontal_segment_distance_ge_one (A B : E3) (hA : A 2 = 1) (hB : B 2 = 1) :
    1 ≤ segmentDistance0 A B := by
  apply (Metric.le_infDist ⟨A, left_mem_segment ℝ A B⟩).mpr
  intro X hX
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hX
  have hz : (a • A + b • B) 2 = 1 := by simp [hA, hB, hab]
  have hh := PiLp.norm_apply_le (a • A + b • B) (2 : Fin 3)
  rw [hz] at hh
  simpa only [dist_zero_left, Real.norm_eq_abs, abs_one] using hh

lemma shieldsSharp_edges_lower (ε : ℝ) :
    3 ≤ edgeDistanceSum (shieldsSharpConfig ε) 0 := by
  have h01 := horizontal_segment_distance_ge_one (shieldsSharpConfig ε 0)
    (shieldsSharpConfig ε 1) rfl rfl
  have h02 := horizontal_segment_distance_ge_one (shieldsSharpConfig ε 0)
    (shieldsSharpConfig ε 2) rfl rfl
  have h12 := horizontal_segment_distance_ge_one (shieldsSharpConfig ε 1)
    (shieldsSharpConfig ε 2) rfl rfl
  have h03 := segmentDistance0_nonneg (shieldsSharpConfig ε 0) (shieldsSharpConfig ε 3)
  have h13 := segmentDistance0_nonneg (shieldsSharpConfig ε 1) (shieldsSharpConfig ε 3)
  have h23 := segmentDistance0_nonneg (shieldsSharpConfig ε 2) (shieldsSharpConfig ε 3)
  rw [edgeDistanceSum_fin_four]
  change 3 ≤ segmentDistance0 _ _ + segmentDistance0 _ _ + segmentDistance0 _ _ +
    segmentDistance0 _ _ + segmentDistance0 _ _ + segmentDistance0 _ _
  linarith

lemma shieldsSharp_radius_upper (ε : ℝ) (hε : 0 < ε) :
    vertexSum (shieldsSharpConfig ε) 0 ≤ 3 + ε + 2 * ε ^ 2 := by
  have h0 : ‖vec3 ε 0 1‖ ≤ 1 + ε ^ 2 / 2 := by
    nlinarith [vec3_norm_sq ε 0 1, sq_nonneg (‖vec3 ε 0 1‖ - 1)]
  have h1 : ‖vec3 0 ε 1‖ ≤ 1 + ε ^ 2 / 2 := by
    nlinarith [vec3_norm_sq 0 ε 1, sq_nonneg (‖vec3 0 ε 1‖ - 1)]
  have h2 : ‖vec3 (-ε) (-ε) 1‖ ≤ 1 + ε ^ 2 := by
    nlinarith [vec3_norm_sq (-ε) (-ε) 1, sq_nonneg (‖vec3 (-ε) (-ε) 1‖ - 1)]
  have h3 : ‖vec3 0 0 (-ε)‖ = ε := by
    nlinarith [vec3_norm_sq 0 0 (-ε), norm_nonneg (vec3 0 0 (-ε))]
  simp only [vertexSum, dist_zero_left, Fin.sum_univ_four, shieldsSharpConfig,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  linarith

/-- The constant one cannot be decreased, even for strictly interior points. -/
theorem shields_vertex_edge_sharpness (c : ℝ) (hc : c < 1) :
    ∃ V : Config, Nondegenerate V ∧ (0 : E3) ∈ interior (carrier V) ∧
      c * vertexSum V 0 < faceDistanceSum V 0 2 := by
  by_cases hcp : 0 < c
  · have hh : 0 < min 1 ((1 - c) / c) :=
      lt_min (by norm_num) (div_pos (sub_pos.mpr hc) hcp)
    obtain ⟨ε, hε, hεmax⟩ := exists_between hh
    have hε1 : ε < 1 := hεmax.trans_le (min_le_left _ _)
    have hεq : ε < (1 - c) / c := hεmax.trans_le (min_le_right _ _)
    refine ⟨shieldsSharpConfig ε, shieldsSharpConfig_nondegenerate ε hε,
      shieldsSharp_zero_interior ε hε, ?_⟩
    have hR := shieldsSharp_radius_upper ε hε
    have hD := shieldsSharp_edges_lower ε
    rw [edgeDistanceSum_eq_faceDistanceSum] at hD
    have hεsq : ε ^ 2 < ε := by
      simpa only [pow_two, mul_one] using mul_lt_mul_of_pos_left hε1 hε
    have hR' : vertexSum (shieldsSharpConfig ε) 0 < 3 + 3 * ε := by linarith
    have hmult := mul_lt_mul_of_pos_left hR' hcp
    have hsmall := (lt_div_iff₀ hcp).mp hεq
    nlinarith
  · refine ⟨shieldsSharpConfig 1, shieldsSharpConfig_nondegenerate 1 (by norm_num),
      shieldsSharp_zero_interior 1 (by norm_num), ?_⟩
    have hD := shieldsSharp_edges_lower 1
    rw [edgeDistanceSum_eq_faceDistanceSum] at hD
    have hnonpos := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hcp)
      (vertexSum_nonneg (shieldsSharpConfig 1) 0)
    linarith

def VertexEdgeBound (c : ℝ) : Prop :=
  ∀ V : Config, Nondegenerate V → ∀ P ∈ carrier V,
    faceDistanceSum V P 2 ≤ c * vertexSum V P

theorem vertex_edge_bound_iff (c : ℝ) : VertexEdgeBound c ↔ 1 ≤ c := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨V, hV, hP, hbad⟩ := shields_vertex_edge_sharpness c (lt_of_not_ge hc)
    exact (not_lt_of_ge (h V hV 0 (interior_subset hP))) hbad
  · intro hc V hV P hP
    have h := (shields_vertex_edge V hV P hP).le
    have hmul := mul_le_mul_of_nonneg_right hc (vertexSum_nonneg V P)
    simpa only [one_mul] using h.trans hmul

end ShieldsKazarinoff
