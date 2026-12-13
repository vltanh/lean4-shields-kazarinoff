import ShieldsKazarinoff.OptimalEdgeFaceSharpness

/-!
# Exact optimal coefficient on tetrahedron edges and vertices

The domain is stated by at most two positive barycentric coordinates,
equivalently at most two positive opposite closed-facet distances. The
existing boundary theorem gives the strict lower coefficient `5/2`.
The explicit thin family supplies its upper obstruction on that same
domain. Thus this restricted optimal value is fully identified.

The unrestricted interior/facet lower bound is not assumed or proved here.
This is an uncompiled source draft.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.OptimalEdgeFaceSharpness
open FiniteGeometry

@[simp] lemma point_zero : point 0 = (0 : E3) := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [point, vec3]

lemma zero_enclosed (ε : ℝ) (hε : ε ≠ 0) : Encloses (configuration ε) 0 := by
  apply (encloses_iff_weights (configuration ε) 0).mpr
  refine ⟨weights ε 0, ?_, weights_sum ε 0, weights_combination ε hε 0⟩
  intro i
  fin_cases i <;> norm_num [weights]

lemma positive_facets_at_zero (ε : ℝ) (hε : ε ≠ 0) :
    positiveFacetIndices (configuration ε) 0 = ({0, 1} : Finset (Fin 4)) := by
  let hV := configuration_nondegenerate ε hε
  have hd : 4 = Module.finrank ℝ E3 + 1 := by simp [E3]
  have hcoord (i : Fin 4) :
      SimplexGeneral.coord (configuration ε) hV hd i 0 = weights ε 0 i := by
    have h := SimplexGeneral.coord_barycentric (configuration ε) hV hd
      (weights ε 0) (weights_sum ε 0) i
    rwa [weights_combination ε hε 0] at h
  rw [SimplexGeneral.positiveFacetIndices_eq_coord_support
    (configuration ε) hV hd (by decide) 0 (zero_enclosed ε hε)]
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcoord]
  fin_cases i <;> norm_num [weights]

lemma top_vertex_norm_le (ε : ℝ) (hε : 0 ≤ ε) (i : Fin 4)
    (hi : i = 2 ∨ i = 3) : ‖configuration ε i‖ ≤ 1 + ε := by
  rcases hi with rfl | rfl
  · change ‖vec3 0 (-ε) 1‖ ≤ _
    nlinarith [vec3_norm_sq 0 (-ε) 1, norm_nonneg (vec3 0 (-ε) 1)]
  · change ‖vec3 0 ε 1‖ ≤ _
    nlinarith [vec3_norm_sq 0 ε 1, norm_nonneg (vec3 0 ε 1)]

lemma edges_upper_at_zero (ε : ℝ) (hε : 0 ≤ ε) :
    edgeDistanceSum (configuration ε) 0 ≤ 5 + 4 * ε := by
  have h01 : Metric.infDist (0 : E3)
      (segment ℝ (configuration ε 0) (configuration ε 1)) = 0 :=
    Metric.infDist_zero_of_mem (zero_mem_base_edge ε)
  have h23 : Metric.infDist (0 : E3)
      (segment ℝ (configuration ε 2) (configuration ε 3)) ≤ 1 := by
    have h := Metric.infDist_le_dist_of_mem (x := (0 : E3)) (top_midpoint_mem ε)
    have hn : ‖vec3 0 0 1‖ = 1 := point_norm 1 (by norm_num)
    simpa only [dist_zero_left, hn] using h
  have hend (i j : Fin 4) (hj : j = 2 ∨ j = 3) :
      Metric.infDist (0 : E3) (segment ℝ (configuration ε i) (configuration ε j)) ≤
        1 + ε := by
    have h := Metric.infDist_le_dist_of_mem (x := (0 : E3))
      (right_mem_segment ℝ (configuration ε i) (configuration ε j))
    rw [dist_zero_left] at h
    exact h.trans (top_vertex_norm_le ε hε j hj)
  have h02 := hend 0 2 (Or.inl rfl)
  have h03 := hend 0 3 (Or.inr rfl)
  have h12 := hend 1 2 (Or.inl rfl)
  have h13 := hend 1 3 (Or.inr rfl)
  rw [edgeDistanceSum_fin_four, h01]
  linarith

lemma faces_lower_at_zero (ε : ℝ) (hε : 0 < ε) :
    2 - 2 * ε ≤ closedFaceSum (configuration ε) 0 := by
  have h := faces_lower ε 0 hε
  rw [point_zero, sub_zero] at h
  have hfrac : 1 - ε ≤ 1 / (1 + ε) := by
    apply (le_div_iff₀ (by linarith : 0 < 1 + ε)).mpr
    nlinarith [sq_nonneg ε]
  linarith

end ShieldsKazarinoff.OptimalEdgeFaceSharpness

namespace ShieldsKazarinoff
open FiniteGeometry OptimalEdgeFaceSharpness

/-- At a point on the one-dimensional skeleton, the strict coefficient is
`5/2`. The support condition is expressed by actual closed-facet distances. -/
theorem edge_face_five_halves_of_two_positive_facets (V : Config)
    (hV : Nondegenerate V) (P : E3) (hP : P ∈ carrier V)
    (hactive : (positiveFacetIndices V P).card ≤ 2) :
    (5 / 2 : ℝ) * closedFaceSum V P < edgeDistanceSum V P := by
  have hd : 4 = Module.finrank ℝ E3 + 1 := by simp [E3]
  have h := shields_codimension_two_boundary_strict V hV hd (by decide) P hP
  norm_num only [Nat.cast_ofNat, Nat.reduceSub] at h
  rw [e3_facetDistanceSum, ← edgeDistanceSum_eq_faceDistanceSum] at h
  have hm : (((positiveFacetIndices V P).card : ℕ) : ℝ) ≤ 2 := by
    exact_mod_cast hactive
  have hc : (5 / 2 : ℝ) ≤ 4 - (((positiveFacetIndices V P).card : ℝ) + 1) / 2 := by
    linarith
  exact (mul_le_mul_of_nonneg_right hc (closedFaceSum_nonneg V P)).trans_lt h

/-- Every coefficient above `5/2` already fails when the point lies in
an edge interior, represented here by exactly two positive facet distances. -/
theorem edge_face_boundary_upper_obstruction (c : ℝ) (hc : (5 / 2 : ℝ) < c) :
    ∃ V : Config, Nondegenerate V ∧ (0 : E3) ∈ carrier V ∧
      (positiveFacetIndices V 0).card = 2 ∧
      edgeDistanceSum V 0 < c * closedFaceSum V 0 := by
  have hcpos : 0 < c := by linarith
  have hgap : 0 < 2 * c - 5 := by linarith
  have hden : 0 < 4 + 2 * c := by linarith
  have hsmall : 0 < min (1 / 2 : ℝ) ((2 * c - 5) / (4 + 2 * c)) :=
    lt_min (by norm_num) (div_pos hgap hden)
  obtain ⟨ε, hε, hεsmall⟩ := exists_between hsmall
  have hεq : ε < (2 * c - 5) / (4 + 2 * c) := hεsmall.trans_le (min_le_right _ _)
  refine ⟨configuration ε, configuration_nondegenerate ε (ne_of_gt hε),
    zero_enclosed ε (ne_of_gt hε), ?_, ?_⟩
  · rw [positive_facets_at_zero ε (ne_of_gt hε)]
    norm_num
  · have hD := edges_upper_at_zero ε hε.le
    have hH := mul_le_mul_of_nonneg_left (faces_lower_at_zero ε hε) hcpos.le
    have hstrict := (lt_div_iff₀ hden).mp hεq
    nlinarith

def EdgeSupportedBound (c : ℝ) : Prop :=
  ∀ (V : Config), Nondegenerate V → ∀ P ∈ carrier V,
    (positiveFacetIndices V P).card ≤ 2 →
      c * closedFaceSum V P ≤ edgeDistanceSum V P

/-- The exact optimal constant on edges and vertices. This theorem does
not state an unrestricted interior or facet-interior lower bound. -/
theorem edge_supported_bound_iff (c : ℝ) : EdgeSupportedBound c ↔ c ≤ (5 / 2 : ℝ) := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨V, hV, hP, hactive, hbad⟩ :=
      edge_face_boundary_upper_obstruction c (lt_of_not_ge hc)
    exact (not_lt_of_ge (h V hV 0 hP (by omega))) hbad
  · intro hc V hV P hP hactive
    exact (mul_le_mul_of_nonneg_right hc (closedFaceSum_nonneg V P)).trans
      (edge_face_five_halves_of_two_positive_facets V hV P hP hactive).le

end ShieldsKazarinoff
