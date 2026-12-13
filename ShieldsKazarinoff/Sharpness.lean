module

public import ShieldsKazarinoff.CommonGeometry

/-!
# Interior sharpness for the vertex-to-facet inequality

The vertices are `(-1, 0, 0)`, `(1, 0, 0)`, `(0, 1, ε)`, and
`(0, 1, -ε)`. The observation point is `(0, ε², 0)`. Linear functionals
give lower bounds on its distances to the two opposite triangular faces.
-/

@[expose] public section

noncomputable section

open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff

def vec3 (x y z : ℝ) : E3 := WithLp.toLp 2 ![x, y, z]

@[simp] lemma vec3_zero_apply (x y z : ℝ) : vec3 x y z 0 = x := rfl
@[simp] lemma vec3_one_apply (x y z : ℝ) : vec3 x y z 1 = y := rfl
@[simp] lemma vec3_two_apply (x y z : ℝ) : vec3 x y z 2 = z := rfl

lemma vec3_norm_sq (x y z : ℝ) : ‖vec3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_succ, vec3]
  ring

lemma inner_vec3 (x y z : ℝ) (X : E3) :
    ⟪vec3 x y z, X⟫ = x * X 0 + y * X 1 + z * X 2 := by
  simp [PiLp.inner_apply, Real.inner_apply, vec3, Fin.sum_univ_succ]
  ring

def sharpConfig (ε : ℝ) : Config :=
  ![vec3 (-1) 0 0, vec3 1 0 0, vec3 0 1 ε, vec3 0 1 (-ε)]

def sharpPoint (ε : ℝ) : E3 := vec3 0 (ε ^ 2) 0

lemma sharpConfig_nondegenerate (ε : ℝ) (hε : ε ≠ 0) :
    Nondegenerate (sharpConfig ε) := by
  rw [nondegenerate_iff]
  intro w hw hsum i
  have h0 := congrArg (fun X : E3 => X 0) hsum
  have h1 := congrArg (fun X : E3 => X 1) hsum
  have h2 := congrArg (fun X : E3 => X 2) hsum
  simp [sharpConfig, vec3, Fin.sum_univ_succ] at hw h0 h1 h2
  have h23 : w 2 - w 3 = 0 := by
    apply (mul_eq_zero.mp (show ε * (w 2 - w 3) = 0 by nlinarith)).resolve_left hε
  have hw0 : w 0 = 0 := by linarith
  have hw1 : w 1 = 0 := by linarith
  have hw2 : w 2 = 0 := by linarith
  have hw3 : w 3 = 0 := by linarith
  fin_cases i <;> assumption

/-- Affine barycentric coordinate functions for the explicit tetrahedron. -/
def sharpWeights (ε : ℝ) (X : E3) : Fin 4 → ℝ :=
  ![(1 - X 1 - X 0) / 2, (1 - X 1 + X 0) / 2,
    (X 1 + X 2 / ε) / 2, (X 1 - X 2 / ε) / 2]

lemma sharpWeights_sum (ε : ℝ) (X : E3) : ∑ i, sharpWeights ε X i = 1 := by
  simp [sharpWeights, Fin.sum_univ_succ]
  ring

lemma sharpWeights_combination (ε : ℝ) (hε : ε ≠ 0) (X : E3) :
    (∑ i, sharpWeights ε X i • sharpConfig ε i) = X := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [sharpWeights, sharpConfig, vec3, Fin.sum_univ_succ]
  all_goals field_simp [hε] <;> ring

lemma continuous_sharpWeights (ε : ℝ) (i : Fin 4) :
    Continuous (fun X : E3 => sharpWeights ε X i) := by
  fin_cases i <;> dsimp [sharpWeights] <;> fun_prop

lemma sharpPoint_mem_interior (ε : ℝ) (hε : 0 < ε) (hε2 : ε ^ 2 < 1) :
    sharpPoint ε ∈ interior (carrier (sharpConfig ε)) := by
  let U : Set E3 := {X | ∀ i, 0 < sharpWeights ε X i}
  have hopen : IsOpen U := by
    have hU : U = ⋂ i : Fin 4, {X : E3 | 0 < sharpWeights ε X i} := by
      ext X
      simp [U]
    rw [hU]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (continuous_sharpWeights ε i)
  have hsub : U ⊆ carrier (sharpConfig ε) := by
    intro X hX
    rw [← sharpWeights_combination ε (ne_of_gt hε) X]
    exact mem_carrier_of_barycentric (sharpConfig ε) (sharpWeights ε X)
      (fun i => (hX i).le) (sharpWeights_sum ε X)
  apply interior_maximal hsub hopen
  intro i
  have hsq : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hεabs : |ε| < 1 := by rw [abs_of_pos hε]; nlinarith
  fin_cases i <;> simp [sharpWeights, sharpPoint, vec3] <;> nlinarith

lemma sharpPoint_norm (ε : ℝ) : ‖sharpPoint ε‖ = ε ^ 2 := by
  have h := vec3_norm_sq 0 (ε ^ 2) 0
  have hn := norm_nonneg (sharpPoint ε)
  dsimp [sharpPoint] at hn ⊢
  nlinarith [sq_nonneg ε]

lemma unit_x_norm (s : ℝ) (hs : s ^ 2 = 1) : ‖vec3 s 0 0‖ = 1 := by
  have h := vec3_norm_sq s 0 0
  have hn := norm_nonneg (vec3 s 0 0)
  nlinarith

lemma sharp_apex_norm_le (ε : ℝ) : ‖vec3 0 1 ε‖ ≤ 1 + ε ^ 2 / 2 := by
  have h := vec3_norm_sq 0 1 ε
  have hn := norm_nonneg (vec3 0 1 ε)
  have he := sq_nonneg (ε ^ 2)
  have hb : 0 ≤ 1 + ε ^ 2 / 2 := by positivity
  nlinarith

lemma sharp_vertexSum_at_zero_le (ε : ℝ) :
    vertexSum (sharpConfig ε) 0 ≤ 4 + ε ^ 2 := by
  have ha := unit_x_norm (-1) (by norm_num)
  have hb := unit_x_norm 1 (by norm_num)
  have hc := sharp_apex_norm_le ε
  have hd := sharp_apex_norm_le (-ε)
  simp only [vertexSum, Fin.sum_univ_succ, sharpConfig, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.sum_univ_zero, add_zero, dist_zero_left]
  nlinarith

lemma sharp_vertexSum_le (ε : ℝ) :
    vertexSum (sharpConfig ε) (sharpPoint ε) ≤ 4 + 5 * ε ^ 2 := by
  have hmove : vertexSum (sharpConfig ε) (sharpPoint ε) ≤
      vertexSum (sharpConfig ε) 0 + 4 * ‖sharpPoint ε‖ := by
    calc
      vertexSum (sharpConfig ε) (sharpPoint ε) ≤
          ∑ i : Fin 4, (dist (sharpPoint ε) 0 + dist 0 (sharpConfig ε i)) := by
        apply Finset.sum_le_sum
        intro i _
        exact dist_triangle _ _ _
      _ = vertexSum (sharpConfig ε) 0 + 4 * ‖sharpPoint ε‖ := by
        simp [Finset.sum_add_distrib, vertexSum, dist_zero_right]
        ring
  rw [sharpPoint_norm] at hmove
  linarith [sharp_vertexSum_at_zero_le ε]

lemma inner_constant_on_closedFace (V : Config) (i : Fin 4) (n : E3) (b : ℝ)
    (hvertex : ∀ j, j ≠ i → ⟪n, V j⟫ = b)
    {X : E3} (hX : X ∈ closedFace V i) : ⟪n, X⟫ = b := by
  obtain ⟨w, hw, hs, hi, hsum⟩ := closedFace_barycentric hX
  rw [← hsum, inner_sum]
  simp_rw [real_inner_smul_right]
  calc
    ∑ j, w j * ⟪n, V j⟫ = ∑ j, w j * b := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hji : j = i
      · subst j
        simp [hi]
      · rw [hvertex j hji]
    _ = b := by rw [← Finset.sum_mul, hs, one_mul]

lemma diag_norm (s : ℝ) (hs : s ^ 2 = 1) :
    ‖vec3 s 1 0‖ = Real.sqrt 2 := by
  have h := vec3_norm_sq s 1 0
  have hn := norm_nonneg (vec3 s 1 0)
  nlinarith [sqrt_two_sq, sqrt_two_pos]

lemma linear_face_lower_bound (V : Config) (i : Fin 4) (P n : E3)
    (hn : ‖n‖ = Real.sqrt 2) (b : ℝ)
    (hvertex : ∀ j, j ≠ i → ⟪n, V j⟫ = b) :
    (b - ⟪n, P⟫) / Real.sqrt 2 ≤ Metric.infDist P (closedFace V i) := by
  apply (Metric.le_infDist (closedFace_nonempty V i)).mpr
  intro X hX
  apply (div_le_iff₀ sqrt_two_pos).mpr
  have hinner := real_inner_le_norm n (X - P)
  rw [inner_sub_right, inner_constant_on_closedFace V i n b hvertex hX, hn] at hinner
  rw [norm_sub_rev] at hinner
  simpa only [dist_eq_norm, mul_comm] using hinner

lemma sharp_closedFaceSum_lower (ε : ℝ) :
    Real.sqrt 2 * (1 - ε ^ 2) ≤ closedFaceSum (sharpConfig ε) (sharpPoint ε) := by
  have h0 := linear_face_lower_bound (sharpConfig ε) 0 (sharpPoint ε)
    (vec3 1 1 0) (diag_norm 1 (by norm_num)) 1 (by
      intro j hj
      fin_cases j <;> simp_all [sharpConfig, inner_vec3])
  have h1 := linear_face_lower_bound (sharpConfig ε) 1 (sharpPoint ε)
    (vec3 (-1) 1 0) (diag_norm (-1) (by norm_num)) 1 (by
      intro j hj
      fin_cases j <;> simp_all [sharpConfig, inner_vec3])
  simp [inner_vec3, sharpPoint] at h0 h1
  change _ ≤ Metric.infDist (sharpPoint ε) (closedFace (sharpConfig ε) 0) at h0
  change _ ≤ Metric.infDist (sharpPoint ε) (closedFace (sharpConfig ε) 1) at h1
  have h2 := Metric.infDist_nonneg (x := sharpPoint ε) (s := closedFace (sharpConfig ε) 2)
  have h3 := Metric.infDist_nonneg (x := sharpPoint ε) (s := closedFace (sharpConfig ε) 3)
  have hfactor : 2 * ((1 - ε ^ 2) / Real.sqrt 2) =
      Real.sqrt 2 * (1 - ε ^ 2) := by
    field_simp [ne_of_gt sqrt_two_pos]
    nlinarith [sqrt_two_sq]
  unfold closedFaceSum
  rw [Fin.sum_univ_four]
  linarith

/-- No constant greater than 2√2 works, even when P must be strictly interior.
The proof is independent of the unrestricted inequality and its geometric transfer. -/
theorem sharpness_interior (c : ℝ) (hc : kappa < c) :
    ∃ V : Config, Nondegenerate V ∧ ∃ P : E3,
      P ∈ interior (carrier V) ∧ vertexSum V P < c * closedFaceSum V P := by
  have hcpos : 0 < c := kappa_pos.trans hc
  have hgap : 0 < c * Real.sqrt 2 - 4 := by
    have h := mul_lt_mul_of_pos_right hc sqrt_two_pos
    dsimp [kappa] at h
    nlinarith [sqrt_two_sq]
  have hB : 0 < 5 + c * Real.sqrt 2 := by positivity
  have hsmall : 0 < min 1 ((c * Real.sqrt 2 - 4) / (5 + c * Real.sqrt 2)) := by
    exact lt_min (by norm_num) (div_pos hgap hB)
  obtain ⟨t, ht, htmax⟩ := exists_between hsmall
  have ht1 : t < 1 := lt_of_lt_of_le htmax (min_le_left _ _)
  have htq : t < (c * Real.sqrt 2 - 4) / (5 + c * Real.sqrt 2) :=
    lt_of_lt_of_le htmax (min_le_right _ _)
  let ε := Real.sqrt t
  have hε : 0 < ε := Real.sqrt_pos.mpr ht
  have hεsq : ε ^ 2 = t := Real.sq_sqrt ht.le
  have hε1 : ε ^ 2 < 1 := by simpa [hεsq] using ht1
  refine ⟨sharpConfig ε, sharpConfig_nondegenerate ε (ne_of_gt hε),
    sharpPoint ε, sharpPoint_mem_interior ε hε hε1, ?_⟩
  have hR := sharp_vertexSum_le ε
  have hH := mul_le_mul_of_nonneg_left (sharp_closedFaceSum_lower ε) hcpos.le
  have hstrict := (lt_div_iff₀ hB).mp htq
  rw [hεsq] at hR hH
  nlinarith

theorem no_larger_closed_constant (c : ℝ) (hc : kappa < c) : ¬ ClosedBound c := by
  intro hbound
  obtain ⟨V, hV, P, hP, hstrict⟩ := sharpness_interior c hc
  exact (not_lt_of_ge (hbound V hV P (interior_subset hP))) hstrict

end ShieldsKazarinoff
