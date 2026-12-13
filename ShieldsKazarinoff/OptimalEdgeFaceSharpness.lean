import ShieldsKazarinoff.Sharpness
import ShieldsKazarinoff.FinitePairs
import ShieldsKazarinoff.ShieldsFacetGeneralBoundary

/-!
# The upper obstruction `5/2` for the optimal edge–face coefficient

The actual tetrahedron has vertices `(-1/ε,0,0)`, `(1/ε,0,0)`,
`(0,-ε,1)`, `(0,ε,1)`. The point `(0,0,ε)` is strictly interior for
`0 < ε < 1`. Endpoint and midpoint witnesses give `D₁ ≤ 5`; two
linear functionals give `D₂ ≥ 2-4ε`. Consequently every coefficient
strictly above `5/2` fails, even on the interior domain.

This is only the upper obstruction on the best universal lower coefficient.
It does not prove the unrestricted lower inequality with coefficient `5/2`.
All proofs are uncompiled source drafts. No build or evaluator was run.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.OptimalEdgeFaceSharpness
open FiniteGeometry

def configuration (ε : ℝ) : Config :=
  ![vec3 (-ε⁻¹) 0 0, vec3 ε⁻¹ 0 0,
    vec3 0 (-ε) 1, vec3 0 ε 1]

def point (t : ℝ) : E3 := vec3 0 0 t

theorem configuration_nondegenerate (ε : ℝ) (hε : ε ≠ 0) :
    Nondegenerate (configuration ε) := by
  rw [nondegenerate_iff]
  intro w hw hv i
  have h0 := congrArg (fun X : E3 => X 0) hv
  have h1 := congrArg (fun X : E3 => X 1) hv
  have h2 := congrArg (fun X : E3 => X 2) hv
  simp [configuration, vec3, Fin.sum_univ_four] at hw h0 h1 h2
  have h01 : w 0 = w 1 := by
    have hz : ε⁻¹ * (w 0 - w 1) = 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (inv_ne_zero hε))
  have h23 : w 2 = w 3 := by
    have hz : ε * (w 2 - w 3) = 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hε)
  have hw0 : w 0 = 0 := by linarith
  have hw1 : w 1 = 0 := by linarith
  have hw2 : w 2 = 0 := by linarith
  have hw3 : w 3 = 0 := by linarith
  fin_cases i <;> assumption

def weights (ε : ℝ) (X : E3) : Fin 4 → ℝ :=
  ![(1 - X 2 - ε * X 0) / 2, (1 - X 2 + ε * X 0) / 2,
    (X 2 - X 1 / ε) / 2, (X 2 + X 1 / ε) / 2]

lemma weights_sum (ε : ℝ) (X : E3) : (∑ i, weights ε X i) = 1 := by
  simp [weights, Fin.sum_univ_four]
  ring

lemma weights_combination (ε : ℝ) (hε : ε ≠ 0) (X : E3) :
    (∑ i, weights ε X i • configuration ε i) = X := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [weights, configuration, vec3, Fin.sum_univ_four]
  all_goals field_simp [hε] <;> ring

lemma weights_continuous (ε : ℝ) (i : Fin 4) :
    Continuous (fun X : E3 => weights ε X i) := by
  fin_cases i <;> dsimp [weights] <;> fun_prop

lemma point_interior (ε t : ℝ) (hε : ε ≠ 0) (ht : 0 < t) (ht1 : t < 1) :
    point t ∈ interior (carrier (configuration ε)) := by
  let U : Set E3 := {X | ∀ i, 0 < weights ε X i}
  have hopen : IsOpen U := by
    have hU : U = ⋂ i : Fin 4, {X : E3 | 0 < weights ε X i} := by
      ext X
      simp [U]
    rw [hU]
    exact isOpen_iInter_of_finite (fun i =>
      isOpen_lt continuous_const (weights_continuous ε i))
  have hsub : U ⊆ carrier (configuration ε) := by
    intro X hX
    rw [← weights_combination ε hε X]
    exact mem_carrier_of_barycentric (configuration ε) (weights ε X)
      (fun i => (hX i).le) (weights_sum ε X)
  apply interior_maximal hsub hopen
  intro i
  fin_cases i <;> simp [weights, point, vec3] <;> linarith

lemma zero_mem_base_edge (ε : ℝ) :
    (0 : E3) ∈ segment ℝ (configuration ε 0) (configuration ε 1) := by
  refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [configuration, vec3] <;> ring

lemma top_midpoint_mem (ε : ℝ) :
    vec3 0 0 1 ∈ segment ℝ (configuration ε 2) (configuration ε 3) := by
  refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [configuration, vec3] <;> ring

lemma point_norm (t : ℝ) (ht : 0 ≤ t) : ‖point t‖ = t := by
  have hsq := vec3_norm_sq 0 0 t
  have hn := norm_nonneg (point t)
  dsimp [point] at hn ⊢
  nlinarith

lemma distance_top_midpoint (t : ℝ) (ht1 : t ≤ 1) :
    dist (point t) (vec3 0 0 1) = 1 - t := by
  have heq : point t - vec3 0 0 1 = vec3 0 0 (t - 1) := by
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [point, vec3]
  rw [dist_eq_norm, heq]
  nlinarith [vec3_norm_sq 0 0 (t - 1), norm_nonneg (vec3 0 0 (t - 1))]

lemma distance_top_vertex_le_one (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (i : Fin 4) (hi : i = 2 ∨ i = 3) :
    dist (point ε) (configuration ε i) ≤ 1 := by
  have hs : 0 ≤ ε * (1 - ε) := mul_nonneg hε (sub_nonneg.mpr hε1)
  rcases hi with rfl | rfl
  · have heq : point ε - configuration ε 2 = vec3 0 ε (ε - 1) := by
      apply PiLp.ext
      intro j
      fin_cases j <;> simp [point, configuration, vec3]
    rw [dist_eq_norm, heq]
    nlinarith [vec3_norm_sq 0 ε (ε - 1), norm_nonneg (vec3 0 ε (ε - 1))]
  · have heq : point ε - configuration ε 3 = vec3 0 (-ε) (ε - 1) := by
      apply PiLp.ext
      intro j
      fin_cases j <;> simp [point, configuration, vec3]
    rw [dist_eq_norm, heq]
    nlinarith [vec3_norm_sq 0 (-ε) (ε - 1), norm_nonneg (vec3 0 (-ε) (ε - 1))]

lemma edges_upper_interior (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    edgeDistanceSum (configuration ε) (point ε) ≤ 5 := by
  have h01 : Metric.infDist (point ε)
      (segment ℝ (configuration ε 0) (configuration ε 1)) ≤ ε := by
    have h := Metric.infDist_le_dist_of_mem (x := point ε) (zero_mem_base_edge ε)
    simpa only [dist_zero_right, point_norm ε hε] using h
  have h23 : Metric.infDist (point ε)
      (segment ℝ (configuration ε 2) (configuration ε 3)) ≤ 1 - ε := by
    have h := Metric.infDist_le_dist_of_mem (x := point ε) (top_midpoint_mem ε)
    rw [distance_top_midpoint ε hε1] at h
    exact h
  have h02 := (Metric.infDist_le_dist_of_mem (x := point ε)
    (right_mem_segment ℝ (configuration ε 0) (configuration ε 2))).trans
      (distance_top_vertex_le_one ε hε hε1 2 (Or.inl rfl))
  have h03 := (Metric.infDist_le_dist_of_mem (x := point ε)
    (right_mem_segment ℝ (configuration ε 0) (configuration ε 3))).trans
      (distance_top_vertex_le_one ε hε hε1 3 (Or.inr rfl))
  have h12 := (Metric.infDist_le_dist_of_mem (x := point ε)
    (right_mem_segment ℝ (configuration ε 1) (configuration ε 2))).trans
      (distance_top_vertex_le_one ε hε hε1 2 (Or.inl rfl))
  have h13 := (Metric.infDist_le_dist_of_mem (x := point ε)
    (right_mem_segment ℝ (configuration ε 1) (configuration ε 3))).trans
      (distance_top_vertex_le_one ε hε hε1 3 (Or.inr rfl))
  rw [edgeDistanceSum_fin_four]
  linarith

lemma normal_norm_le (ε : ℝ) (hε : 0 ≤ ε) (s : ℝ) (hs : s ^ 2 = 1) :
    ‖vec3 (s * ε) 0 1‖ ≤ 1 + ε := by
  have hsq := vec3_norm_sq (s * ε) 0 1
  rw [mul_pow, hs, one_mul] at hsq
  nlinarith [norm_nonneg (vec3 (s * ε) 0 1)]

lemma linear_face_lower (V : Config) (i : Fin 4) (P n : E3) (M b : ℝ)
    (hM : 0 < M) (hn : ‖n‖ ≤ M)
    (hvertex : ∀ j, j ≠ i → ⟪n, V j⟫_ℝ = b) :
    (b - ⟪n, P⟫_ℝ) / M ≤ Metric.infDist P (closedFace V i) := by
  apply (Metric.le_infDist (closedFace_nonempty V i)).mpr
  intro X hX
  apply (div_le_iff₀ hM).mpr
  have hinner := real_inner_le_norm n (X - P)
  rw [inner_sub_right, inner_constant_on_closedFace V i n b hvertex hX] at hinner
  have hnorm := mul_le_mul_of_nonneg_right hn (norm_nonneg (X - P))
  have hbound := hinner.trans hnorm
  simpa only [dist_eq_norm, norm_sub_rev, mul_comm] using hbound

lemma faces_lower (ε t : ℝ) (hε : 0 < ε) :
    2 * ((1 - t) / (1 + ε)) ≤ closedFaceSum (configuration ε) (point t) := by
  have hp : 0 < 1 + ε := by linarith
  have h0 := linear_face_lower (configuration ε) 0 (point t) (vec3 ε 0 1)
    (1 + ε) 1 hp (by simpa using normal_norm_le ε hε.le 1 (by norm_num)) (by
      intro j hj
      fin_cases j <;> simp_all [configuration, inner_vec3, vec3, ne_of_gt hε])
  have h1 := linear_face_lower (configuration ε) 1 (point t) (vec3 (-ε) 0 1)
    (1 + ε) 1 hp (by simpa using normal_norm_le ε hε.le (-1) (by norm_num)) (by
      intro j hj
      fin_cases j <;> simp_all [configuration, inner_vec3, vec3, ne_of_gt hε])
  simp only [inner_vec3, point, vec3_zero_apply, vec3_one_apply, vec3_two_apply,
    mul_zero, zero_add, one_mul] at h0 h1
  have h2 := Metric.infDist_nonneg (x := point t) (s := closedFace (configuration ε) 2)
  have h3 := Metric.infDist_nonneg (x := point t) (s := closedFace (configuration ε) 3)
  unfold closedFaceSum
  rw [Fin.sum_univ_four]
  linarith

lemma faces_lower_interior (ε : ℝ) (hε : 0 < ε) :
    2 - 4 * ε ≤ closedFaceSum (configuration ε) (point ε) := by
  have hp : 0 < 1 + ε := by linarith
  have hfrac : 1 - 2 * ε ≤ (1 - ε) / (1 + ε) := by
    apply (le_div_iff₀ hp).mpr
    nlinarith [sq_nonneg ε]
  have h := faces_lower ε ε hε
  linarith

end ShieldsKazarinoff.OptimalEdgeFaceSharpness

namespace ShieldsKazarinoff
open FiniteGeometry OptimalEdgeFaceSharpness

/-- Every coefficient above `5/2` fails on a concrete nondegenerate
tetrahedron with a strictly interior observation point. This is independent
of any proposed unrestricted lower bound. -/
theorem edge_face_interior_upper_obstruction (c : ℝ) (hc : (5 / 2 : ℝ) < c) :
    ∃ V : Config, Nondegenerate V ∧ ∃ P : E3,
      P ∈ interior (carrier V) ∧ edgeDistanceSum V P < c * closedFaceSum V P := by
  have hcpos : 0 < c := by linarith
  have hgap : 0 < 2 * c - 5 := by linarith
  have hden : 0 < 4 * c := by linarith
  have hsmall : 0 < min (1 / 2 : ℝ) ((2 * c - 5) / (4 * c)) :=
    lt_min (by norm_num) (div_pos hgap hden)
  obtain ⟨ε, hε, hεsmall⟩ := exists_between hsmall
  have hεhalf : ε < (1 / 2 : ℝ) := hεsmall.trans_le (min_le_left _ _)
  have hεq : ε < (2 * c - 5) / (4 * c) := hεsmall.trans_le (min_le_right _ _)
  refine ⟨configuration ε, configuration_nondegenerate ε (ne_of_gt hε),
    point ε, point_interior ε ε (ne_of_gt hε) hε (by linarith), ?_⟩
  have hD := edges_upper_interior ε hε.le (by linarith)
  have hH := mul_le_mul_of_nonneg_left (faces_lower_interior ε hε) hcpos.le
  have hstrict := (lt_div_iff₀ hden).mp hεq
  nlinarith

/-- Any universal lower coefficient for the edge-to-face sum ratio is at
most `5/2`, even if the domain is restricted to strictly interior points. -/
theorem edge_face_interior_coefficient_le_five_halves (c : ℝ)
    (h : ∀ (V : Config), Nondegenerate V → ∀ P ∈ interior (carrier V),
      c * closedFaceSum V P ≤ edgeDistanceSum V P) : c ≤ (5 / 2 : ℝ) := by
  by_contra hc
  obtain ⟨V, hV, P, hP, hbad⟩ := edge_face_interior_upper_obstruction c (lt_of_not_ge hc)
  exact (not_lt_of_ge (h V hV P hP)) hbad

theorem edge_face_universal_coefficient_le_five_halves (c : ℝ)
    (h : ∀ (V : Config), Nondegenerate V → ∀ P ∈ carrier V,
      c * closedFaceSum V P ≤ edgeDistanceSum V P) : c ≤ (5 / 2 : ℝ) := by
  apply edge_face_interior_coefficient_le_five_halves c
  intro V hV P hP
  exact h V hV P (interior_subset hP)

end ShieldsKazarinoff
