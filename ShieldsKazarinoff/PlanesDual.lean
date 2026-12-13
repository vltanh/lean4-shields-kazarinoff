import ShieldsKazarinoff.Common

/-!
# Affine dual certificates for supporting planes

Uncompiled draft.  A `PlaneModel` records oriented unit equations of the actual
affine spans in `Common.lean`.  Its fields are only geometric incidences; it does
not assume any distance inequality.  The interpolation and Cauchy arguments are
proved here for arbitrary choices of dual vectors.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff

/-- Distance to a unit-normal hyperplane, including points on either side. -/
lemma infDist_unit_hyperplane (n P : E3) (c : ℝ) (hn : ‖n‖ = 1) :
    Metric.infDist P {X : E3 | ⟪n, X⟫_ℝ = c} = |c - ⟪n, P⟫_ℝ| := by
  let t := c - ⟪n, P⟫_ℝ
  let Q := P + t • n
  have hnn : ⟪n, n⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hn]
    norm_num
  have hQ : Q ∈ {X : E3 | ⟪n, X⟫_ℝ = c} := by
    dsimp [Q, t]
    rw [inner_add_right, real_inner_smul_right, hnn]
    ring
  have hdQ : dist P Q = |t| := by
    rw [dist_eq_norm]
    have heq : P - Q = -(t • n) := by dsimp [Q]; abel
    rw [heq, norm_neg, norm_smul, hn, mul_one, Real.norm_eq_abs]
  apply le_antisymm
  · exact (Metric.infDist_le_dist_of_mem hQ).trans_eq hdQ
  · apply (Metric.le_infDist ⟨Q, hQ⟩).2
    intro X hX
    have h := abs_real_inner_le_norm n (P - X)
    change ⟪n, X⟫_ℝ = c at hX
    rw [inner_sub_right, hX, hn, one_mul] at h
    simpa [dist_eq_norm, abs_sub_comm] using h

structure PlaneModel (V : Config) where
  normal : Fin 4 → E3
  level : Fin 4 → ℝ
  unit : ∀ i, ‖normal i‖ = 1
  opposite_strict : ∀ i, ⟪normal i, V i⟫_ℝ < level i
  facet_eq : ∀ i j, j ≠ i → ⟪normal i, V j⟫_ℝ = level i
  plane_eq : ∀ i, (supportingPlane V i : Set E3) =
    {X : E3 | ⟪normal i, X⟫_ℝ = level i}

namespace PlaneModel

def slack {V : Config} (m : PlaneModel V) (i : Fin 4) (P : E3) : ℝ :=
  m.level i - ⟪m.normal i, P⟫_ℝ

def functional {V : Config} (m : PlaneModel V) (P : E3) : ℝ :=
  ∑ i, m.slack i P

lemma vertex_slack_nonneg {V : Config} (m : PlaneModel V) (i j : Fin 4) :
    0 ≤ m.slack i (V j) := by
  by_cases h : j = i
  · subst j
    exact sub_nonneg.mpr (m.opposite_strict i).le
  · simp [slack, m.facet_eq i j h]

lemma vertex_slack_pos {V : Config} (m : PlaneModel V) (i : Fin 4) :
    0 < m.slack i (V i) := sub_pos.mpr (m.opposite_strict i)

lemma vertex_slack_eq_zero {V : Config} (m : PlaneModel V) {i j : Fin 4}
    (hji : j ≠ i) : m.slack i (V j) = 0 := by
  simp [slack, m.facet_eq i j hji]

lemma slack_barycentric {V : Config} (m : PlaneModel V) (i : Fin 4)
    (w : Fin 4 → ℝ) (hw : (∑ j, w j) = 1) :
    m.slack i (∑ j, w j • V j) = ∑ j, w j * m.slack i (V j) := by
  simp only [slack, inner_sum, real_inner_smul_right,
    mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]

lemma functional_barycentric {V : Config} (m : PlaneModel V)
    (w : Fin 4 → ℝ) (hw : (∑ j, w j) = 1) :
    m.functional (∑ j, w j • V j) = ∑ j, w j * m.functional (V j) := by
  simp only [functional, m.slack_barycentric _ w hw, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma slack_nonneg {V : Config} (m : PlaneModel V) {P : E3}
    (hP : P ∈ carrier V) (i : Fin 4) : 0 ≤ m.slack i P := by
  obtain ⟨w, hw, hs, rfl⟩ := carrier_barycentric hP
  rw [m.slack_barycentric i w hs]
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (hw j) (m.vertex_slack_nonneg i j)

lemma infDist_eq_slack {V : Config} (m : PlaneModel V) {P : E3}
    (hP : P ∈ carrier V) (i : Fin 4) :
    Metric.infDist P (supportingPlane V i : Set E3) = m.slack i P := by
  rw [m.plane_eq, infDist_unit_hyperplane _ _ _ (m.unit i)]
  exact abs_of_nonneg (m.slack_nonneg hP i)

lemma distance_sum {V : Config} (m : PlaneModel V) {P : E3}
    (hP : P ∈ carrier V) : planeFaceSum V P = m.functional P := by
  unfold planeFaceSum functional
  exact Finset.sum_congr rfl fun i _ => m.infDist_eq_slack hP i

lemma functional_pos {V : Config} (m : PlaneModel V) {P : E3}
    (hP : P ∈ carrier V) : 0 < m.functional P := by
  obtain ⟨w, hw, hs, rfl⟩ := carrier_barycentric hP
  have hex : ∃ j, 0 < w j := by
    by_contra! hn
    have hz : ∀ j, w j = 0 := fun j => le_antisymm (hn j) (hw j)
    simp [hz] at hs
  obtain ⟨j, hj⟩ := hex
  rw [m.functional_barycentric w hs]
  apply Finset.sum_pos'
  · intro i _
    exact mul_nonneg (hw i) (Finset.sum_nonneg fun k _ =>
      m.vertex_slack_nonneg k i)
  · refine ⟨j, Finset.mem_univ j, mul_pos hj ?_⟩
    exact (m.vertex_slack_pos j).trans_le
      (Finset.single_le_sum (fun k _ => m.vertex_slack_nonneg k j)
        (Finset.mem_univ j))

end PlaneModel

def dualValue (V u : Config) (P : E3) : ℝ :=
  ∑ i, ⟪P - V i, u i⟫_ℝ

lemma dualValue_linear (V u : Config) (P : E3) :
    dualValue V u P = ⟪P, ∑ i, u i⟫_ℝ - ∑ i, ⟪V i, u i⟫_ℝ := by
  simp [dualValue, inner_sub_left, inner_sum, Finset.sum_sub_distrib]

lemma dualValue_barycentric (V u : Config) (w : Fin 4 → ℝ)
    (hw : (∑ j, w j) = 1) :
    dualValue V u (∑ j, w j • V j) = ∑ j, w j * dualValue V u (V j) := by
  simp only [dualValue_linear, sum_inner, real_inner_smul_left,
    mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]

lemma dualValue_le_vertexSum (V u : Config) (hu : ∀ i, ‖u i‖ ≤ 1) (P : E3) :
    dualValue V u P ≤ vertexSum V P := by
  apply Finset.sum_le_sum
  intro i _
  calc
    ⟪P - V i, u i⟫_ℝ ≤ ‖P - V i‖ * ‖u i‖ := real_inner_le_norm _ _
    _ ≤ ‖P - V i‖ * 1 := mul_le_mul_of_nonneg_left (hu i) (norm_nonneg _)
    _ = dist P (V i) := by rw [mul_one, dist_eq_norm]

lemma dualValue_lt_vertexSum (V u : Config) (hu : ∀ i, ‖u i‖ ≤ 1) (P : E3)
    (hstrict : ∃ i, ⟪P - V i, u i⟫_ℝ < dist P (V i)) :
    dualValue V u P < vertexSum V P := by
  apply Finset.sum_lt_sum
  · intro i _
    calc
      ⟪P - V i, u i⟫_ℝ ≤ ‖P - V i‖ * ‖u i‖ := real_inner_le_norm _ _
      _ ≤ ‖P - V i‖ * 1 := mul_le_mul_of_nonneg_left (hu i) (norm_nonneg _)
      _ = dist P (V i) := by rw [mul_one, dist_eq_norm]
  · obtain ⟨i, hi⟩ := hstrict
    exact ⟨i, Finset.mem_univ i, hi⟩

/-- Four vertex inequalities suffice because both certificate functionals are
affine.  The vectors can have norm less than one. -/
theorem vertex_dual_certificate {V : Config} (m : PlaneModel V) (u : Config)
    (hvertices : ∀ j, kappa * m.functional (V j) ≤ dualValue V u (V j))
    {P : E3} (hP : P ∈ carrier V) :
    kappa * planeFaceSum V P ≤ dualValue V u P := by
  rw [m.distance_sum hP]
  obtain ⟨w, hw, hs, rfl⟩ := carrier_barycentric hP
  rw [m.functional_barycentric w hs, dualValue_barycentric V u w hs,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    kappa * (w i * m.functional (V i)) = w i * (kappa * m.functional (V i)) := by ring
    _ ≤ w i * dualValue V u (V i) :=
      mul_le_mul_of_nonneg_left (hvertices i) (hw i)

theorem plane_bound_of_vertex_dual {V : Config} (m : PlaneModel V) (u : Config)
    (hu : ∀ i, ‖u i‖ ≤ 1)
    (hvertices : ∀ j, kappa * m.functional (V j) ≤ dualValue V u (V j))
    {P : E3} (hP : P ∈ carrier V) :
    kappa * planeFaceSum V P ≤ vertexSum V P :=
  (vertex_dual_certificate m u hvertices hP).trans (dualValue_le_vertexSum V u hu P)

theorem strict_plane_bound_of_vertex_dual {V : Config} (m : PlaneModel V) (u : Config)
    (hu : ∀ i, ‖u i‖ ≤ 1)
    (hvertices : ∀ j, kappa * m.functional (V j) ≤ dualValue V u (V j))
    {P : E3} (hP : P ∈ carrier V)
    (hstrict : ∃ i, ⟪P - V i, u i⟫_ℝ < dist P (V i)) :
    kappa * planeFaceSum V P < vertexSum V P :=
  (vertex_dual_certificate m u hvertices hP).trans_lt
    (dualValue_lt_vertexSum V u hu P hstrict)

/-- If every vertex margin is strict, barycentric interpolation is strict even
when some individual Cauchy inequalities are equalities. -/
theorem strict_plane_bound_of_strict_vertex_dual {V : Config}
    (m : PlaneModel V) (u : Config) (hu : ∀ i, ‖u i‖ ≤ 1)
    (hvertices : ∀ j, kappa * m.functional (V j) < dualValue V u (V j))
    {P : E3} (hP : P ∈ carrier V) :
    kappa * planeFaceSum V P < vertexSum V P := by
  apply lt_of_lt_of_le _ (dualValue_le_vertexSum V u hu P)
  rw [m.distance_sum hP]
  obtain ⟨w, hw, hs, rfl⟩ := carrier_barycentric hP
  rw [m.functional_barycentric w hs, dualValue_barycentric V u w hs,
    Finset.mul_sum]
  have hex : ∃ j, 0 < w j := by
    by_contra! hn
    have hz : ∀ j, w j = 0 := fun j => le_antisymm (hn j) (hw j)
    simp [hz] at hs
  apply Finset.sum_lt_sum
  · intro j _
    nlinarith [mul_le_mul_of_nonneg_left (hvertices j).le (hw j)]
  · obtain ⟨j, hj⟩ := hex
    refine ⟨j, Finset.mem_univ j, ?_⟩
    nlinarith [mul_lt_mul_of_pos_left (hvertices j) hj]

end ShieldsKazarinoff
