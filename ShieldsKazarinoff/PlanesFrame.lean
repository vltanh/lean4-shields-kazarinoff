import ShieldsKazarinoff.PlanesCoordinates
import ShieldsKazarinoff.PlanesRepair

/-!
# Constructing the projected-normal repair frame

Uncompiled draft.  The side normals are projected into the base plane and
normalized.  The positive balancing weights are scale divided by altitude.
This constructs `RepairGeometry`.  `PlanesRadial.lean` identifies its
swapped-normal vectors with the circle radial vectors by explicit Gram algebra.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff

lemma coordGradient_sum_eq_zero (V : Config) (hV : Nondegenerate V) :
    (∑ i, coordGradient V hV i) = 0 := by
  have hinner : ∀ X : E3, ⟪∑ i, coordGradient V hV i, X⟫_ℝ = 0 := by
    intro X
    have hs : (∑ i, tetraCoord V hV i X) = 1 :=
      (tetraBasis V hV).sum_coord_apply_eq_one X
    have hz : (∑ i, tetraCoord V hV i 0) = 1 :=
      (tetraBasis V hV).sum_coord_apply_eq_one 0
    simp_rw [tetraCoord_decomposition V hV _ X] at hs
    rw [Finset.sum_add_distrib, hz] at hs
    rw [sum_inner]
    linarith
  have h := hinner (∑ i, coordGradient V hV i)
  rw [real_inner_self_eq_norm_sq] at h
  exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero h)

lemma geometric_normal_div_altitude (V : Config) (hV : Nondegenerate V) (i : Fin 4) :
    ((geometricPlaneModel V hV).slack i (V i))⁻¹ •
      (geometricPlaneModel V hV).normal i = -coordGradient V hV i := by
  have hgrad : ‖coordGradient V hV i‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (coordGradient_ne_zero V hV i)
  have hH : (geometricPlaneModel V hV).slack i (V i) =
      1 / ‖coordGradient V hV i‖ := by
    change coordLevel V hV i - ⟪coordNormal V hV i, V i⟫_ℝ = _
    rw [coord_slack, tetraCoord_vertex_same]
  rw [hH, one_div, inv_inv]
  change ‖coordGradient V hV i‖ • coordNormal V hV i = -coordGradient V hV i
  simp [coordNormal, smul_smul, hgrad]

lemma geometric_weighted_normal_balance (V : Config) (hV : Nondegenerate V) :
    (∑ i, ((geometricPlaneModel V hV).slack i (V i))⁻¹ •
      (geometricPlaneModel V hV).normal i) = 0 := by
  simp only [geometric_normal_div_altitude, Finset.sum_neg_distrib,
    coordGradient_sum_eq_zero, neg_zero]

/-- Every nondegenerate tetrahedron has a projected-normal repair frame for
the base opposite its final vertex.  No circle or apex margin is assumed. -/
theorem exists_repairGeometry (V : Config) (hV : Nondegenerate V) :
    Nonempty (RepairGeometry V (geometricPlaneModel V hV)) := by
  classical
  let m := geometricPlaneModel V hV
  let axis := m.normal (Fin.last 3)
  let H : Fin 4 → ℝ := fun i => m.slack i (V i)
  have hH : ∀ i, 0 < H i := fun i => m.vertex_slack_pos i
  have haxis : ‖axis‖ = 1 := m.unit (Fin.last 3)
  have haxis2 : ⟪axis, axis⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, haxis]
    norm_num
  let z : Fin 3 → ℝ := fun i => ⟪m.normal i.castSucc, axis⟫_ℝ
  let x : Fin 3 → E3 := fun i => m.normal i.castSucc - z i • axis
  let scale : Fin 3 → ℝ := fun i => ‖x i‖
  have hxorth : ∀ i, ⟪x i, axis⟫_ℝ = 0 := by
    intro i
    simp [x, inner_sub_left, real_inner_smul_left, haxis2, z]
  have hxne : ∀ i, x i ≠ 0 := by
    intro i hzero
    have hparallel : m.normal i.castSucc = z i • axis := sub_eq_zero.mp hzero
    obtain ⟨j, hji⟩ := exists_ne i
    have hD := m.facet_eq i.castSucc (Fin.last 3) (by simp)
    have hA := m.facet_eq i.castSucc j.castSucc (by simpa using hji)
    have hbase := m.facet_eq (Fin.last 3) j.castSucc (by simp)
    have hstrict := m.opposite_strict (Fin.last 3)
    change ⟪axis, V j.castSucc⟫_ℝ = m.level (Fin.last 3) at hbase
    change ⟪axis, V (Fin.last 3)⟫_ℝ < m.level (Fin.last 3) at hstrict
    rw [hparallel, real_inner_smul_left] at hD hA
    rw [hbase] at hA
    have hmul : z i * (⟪axis, V (Fin.last 3)⟫_ℝ - m.level (Fin.last 3)) = 0 := by
      nlinarith only [hD, hA]
    have hz : z i = 0 := (mul_eq_zero.mp hmul).resolve_right
      (ne_of_lt (sub_neg.mpr hstrict))
    have hnorm := m.unit i.castSucc
    rw [hparallel, hz, zero_smul, norm_zero] at hnorm
    norm_num at hnorm
  have hs : ∀ i, 0 < scale i := fun i => norm_pos_iff.mpr (hxne i)
  have hpyth : ∀ i, scale i ^ 2 + z i ^ 2 = 1 := by
    intro i
    have h := norm_sub_sq_real (m.normal i.castSucc) (z i • axis)
    simp only [m.unit, real_inner_smul_right, norm_smul, haxis, mul_one,
      Real.norm_eq_abs, sq_abs] at h
    change scale i ^ 2 = 1 ^ 2 - 2 * (z i * z i) + z i ^ 2 at h
    nlinarith only [h]
  have hsle : ∀ i, scale i ≤ 1 := by
    intro i
    nlinarith [hpyth i, hs i, sq_nonneg (z i)]
  let v : Fin 3 → E3 := fun i => (scale i)⁻¹ • x i
  have hv : ∀ i, ‖v i‖ = 1 := by
    intro i
    simp [v, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hs i)),
      show ‖x i‖ = scale i from rfl, ne_of_gt (hs i)]
  have hvorth : ∀ i, ⟪v i, axis⟫_ℝ = 0 := by
    intro i
    simp [v, real_inner_smul_left, hxorth]
  let β : Fin 3 → ℝ := fun i => scale i / H i.castSucc
  have hβ : ∀ i, 0 < β i := fun i => div_pos (hs i) (hH i.castSucc)
  have hfull : (∑ j, (H j)⁻¹ • m.normal j) = 0 :=
    geometric_weighted_normal_balance V hV
  have hbase : (∑ i : Fin 3, (H i.castSucc)⁻¹ • m.normal i.castSucc) =
      -((H (Fin.last 3))⁻¹ • axis) := by
    rw [Fin.sum_univ_castSucc] at hfull
    exact eq_neg_of_add_eq_zero_left hfull
  have hvertical : (∑ i : Fin 3, (H i.castSucc)⁻¹ * z i) = -(H (Fin.last 3))⁻¹ := by
    have h := congrArg (fun X : E3 => ⟪X, axis⟫_ℝ) hbase
    simpa only [sum_inner, real_inner_smul_left, inner_neg_left, haxis2,
      mul_one] using h
  have hbalance : (∑ i, β i • v i) = 0 := by
    have hterm : ∀ i, β i • v i = (H i.castSucc)⁻¹ • x i := by
      intro i
      dsimp [β, v]
      rw [smul_smul]
      congr 1
      field_simp [ne_of_gt (hs i), ne_of_gt (hH i.castSucc)]
    simp only [hterm, x, smul_sub, smul_smul, Finset.sum_sub_distrib,
      hbase, ← Finset.sum_smul, hvertical]
    simp [neg_smul]
  let d : DeficitData := {
    beta := β
    beta_pos := hβ
    v := v
    v_norm := hv
    balance := hbalance
    axis := axis
    axis_norm := haxis
    orthogonal := hvorth
    scale := scale
    scale_pos := hs
    scale_le_one := hsle
    vertical := z
    pythagoras := hpyth }
  let level : Fin 3 → ℝ := fun i =>
    (m.level i.castSucc - z i * m.level (Fin.last 3)) / scale i
  refine ⟨{ data := d, sideLevel := level, side_incidence := ?_, normal_eq := ?_,
    axis_base_normal := rfl, beta_altitude := ?_, base_slack := ?_ }⟩
  · intro i j hji
    have hfacet := m.facet_eq i.castSucc j.castSucc (by simpa using hji)
    have hbasefacet := m.facet_eq (Fin.last 3) j.castSucc (by simp)
    change ⟪V j.castSucc, v i⟫_ℝ = level i
    simp only [v, x, real_inner_smul_right, inner_sub_right]
    rw [real_inner_comm (m.normal i.castSucc) (V j.castSucc),
      real_inner_comm axis (V j.castSucc), hfacet, hbasefacet]
    dsimp [level]
    ring
  · intro i
    change scale i • v i + z i • axis = m.normal i.castSucc
    simp [v, x, smul_smul, ne_of_gt (hs i)]
  · intro i
    change (scale i / H i.castSucc) * H i.castSucc = scale i
    exact div_mul_cancel₀ _ (ne_of_gt (hH i.castSucc))
  · intro i j
    have hbasefacet := m.facet_eq (Fin.last 3) j.castSucc (by simp)
    change m.slack i.castSucc (V j.castSucc) =
      scale i * (level i - ⟪V j.castSucc, v i⟫_ℝ)
    simp only [v, x, real_inner_smul_right, inner_sub_right]
    rw [real_inner_comm (m.normal i.castSucc) (V j.castSucc),
      real_inner_comm axis (V j.castSucc), hbasefacet]
    dsimp [level, PlaneModel.slack]
    field_simp [ne_of_gt (hs i)]
    ring

end ShieldsKazarinoff
