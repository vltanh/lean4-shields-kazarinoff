module

public import ShieldsKazarinoff.PlanesFrame
public import ShieldsKazarinoff.DeficitGram

/-!
# Circle directions from projected facet normals

The factor in the difference identity is the Heron polynomial of the
balancing coefficients divided by `2β₀β₁β₂`.
-/

@[expose] public section

noncomputable section
open Set Finset Module
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff

lemma faceVertices_last_eq_range (V : Config) :
    faceVertices V (Fin.last 3) = Set.range (fun i : Fin 3 => V i.castSucc) := by
  ext X
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
    exact ⟨j, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.castSucc, Fin.castSucc_ne_last i, rfl⟩

namespace DeficitData

def radialFactor (d : DeficitData) : ℝ :=
  (2 * ((d.beta 0) ^ 2 * (d.beta 1) ^ 2 +
      (d.beta 0) ^ 2 * (d.beta 2) ^ 2 + (d.beta 1) ^ 2 * (d.beta 2) ^ 2) -
    (d.beta 0) ^ 4 - (d.beta 1) ^ 4 - (d.beta 2) ^ 4) /
    (2 * d.beta 0 * d.beta 1 * d.beta 2)

lemma radialFactor_gram (d : DeficitData) :
    d.radialFactor = (2 * d.beta 0 * d.beta 1 / d.beta 2) *
      (1 - ⟪d.v 0, d.v 1⟫ ^ 2) := by
  rw [d.inner_eq_triGram 0 1]
  norm_num [radialFactor, triGram, Fin.sum_univ_three]
  field_simp [ne_of_gt (d.beta_pos 0), ne_of_gt (d.beta_pos 1), ne_of_gt (d.beta_pos 2)]
  <;> ring

lemma baseUnit_difference_inner (d : DeficitData) (i j k : Fin 3) :
    ⟪d.baseUnit i - d.baseUnit j, d.v k⟫ = d.radialFactor *
      ((if i = k then (1 : ℝ) else 0) - (if j = k then (1 : ℝ) else 0)) / d.beta k := by
  have h0 := ne_of_gt (d.beta_pos 0)
  have h1 := ne_of_gt (d.beta_pos 1)
  have h2 := ne_of_gt (d.beta_pos 2)
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals
    simp only [baseUnit, inner_sub_left, real_inner_smul_left, inner_add_left,
      d.inner_eq_triGram]
    norm_num [triGram, radialFactor, Fin.sum_univ_three]
  all_goals field_simp [h0, h1, h2] <;> ring

end DeficitData

namespace RepairGeometry

lemma base_inner {V : Config} {m : PlaneModel V} (g : RepairGeometry V m)
    (i j : Fin 3) :
    ⟪V j.castSucc, g.data.v i⟫ = g.sideLevel i -
      (if j = i then (g.data.beta i)⁻¹ else 0) := by
  by_cases hji : j = i
  · subst j
    rw [if_pos rfl]
    have hs := g.base_slack i i
    have hb := g.beta_altitude i
    have hscale := g.data.scale_pos i
    have hβ := g.data.beta_pos i
    have hmul : g.data.beta i *
        (g.sideLevel i - ⟪V i.castSucc, g.data.v i⟫) = 1 := by
      have hscaled := congrArg (fun t : ℝ => g.data.beta i * t) hs
      have heq : g.data.scale i *
          (g.data.beta i * (g.sideLevel i - ⟪V i.castSucc, g.data.v i⟫) - 1) = 0 := by
        nlinarith only [hscaled, hb]
      have hz := (mul_eq_zero.mp heq).resolve_left (ne_of_gt hscale)
      linarith
    field_simp [ne_of_gt hβ]
    nlinarith only [hmul]
  · simp [hji, g.side_incidence i j hji]

lemma base_edge_inner {V : Config} {m : PlaneModel V} (g : RepairGeometry V m)
    (i j k : Fin 3) :
    ⟪V j.castSucc - V i.castSucc, g.data.v k⟫ =
      ((if i = k then (1 : ℝ) else 0) - (if j = k then (1 : ℝ) else 0)) / g.data.beta k := by
  rw [inner_sub_left, g.base_inner k j, g.base_inner k i]
  split_ifs <;> ring

lemma base_edge_orthogonal {V : Config} {m : PlaneModel V} (g : RepairGeometry V m)
    (i j : Fin 3) :
    ⟪V j.castSucc - V i.castSucc, g.data.axis⟫ = 0 := by
  rw [inner_sub_left, g.axis_base_normal]
  rw [real_inner_comm (m.normal (Fin.last 3)) (V j.castSucc),
    real_inner_comm (m.normal (Fin.last 3)) (V i.castSucc),
    m.facet_eq (Fin.last 3) j.castSucc (Fin.castSucc_ne_last j),
    m.facet_eq (Fin.last 3) i.castSucc (Fin.castSucc_ne_last i), sub_self]

lemma frame_independent {V : Config} {m : PlaneModel V} (g : RepairGeometry V m) :
    LinearIndependent ℝ ![g.data.v 0, g.data.v 1, g.data.axis] := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum i
  have h0 := congrArg (fun X : E3 => ⟪V (0 : Fin 3).castSucc - V (2 : Fin 3).castSucc, X⟫) hsum
  have h1 := congrArg (fun X : E3 => ⟪V (1 : Fin 3).castSucc - V (2 : Fin 3).castSucc, X⟫) hsum
  have h2 := congrArg (fun X : E3 => ⟪g.data.axis, X⟫) hsum
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, inner_add_right, real_inner_smul_right,
    g.base_edge_inner, inner_zero_right] at h0 h1
  norm_num at h0 h1
  have hp0 := g.base_edge_orthogonal 2 0
  have hp1 := g.base_edge_orthogonal 2 1
  change ⟪V 0 - V 2, g.data.axis⟫ = 0 at hp0
  change ⟪V 1 - V 2, g.data.axis⟫ = 0 at hp1
  rw [hp0, mul_zero, add_zero] at h0
  rw [hp1, mul_zero, add_zero] at h1
  have hc0 : c 0 = 0 := by
    have := ne_of_gt (g.data.beta_pos 0)
    field_simp [this] at h0
    linarith
  have hc1 : c 1 = 0 := by
    have := ne_of_gt (g.data.beta_pos 1)
    field_simp [this] at h1
    linarith
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, inner_add_right, real_inner_smul_right, hc0, hc1,
    zero_mul, zero_add, real_inner_self_eq_norm_sq, g.data.axis_norm,
    one_pow, mul_one, inner_zero_right] at h2
  fin_cases i <;> assumption

lemma eq_zero_of_frame_inner {V : Config} {m : PlaneModel V} (g : RepairGeometry V m)
    {X : E3} (h0 : ⟪X, g.data.v 0⟫ = 0) (h1 : ⟪X, g.data.v 1⟫ = 0)
    (haxis : ⟪X, g.data.axis⟫ = 0) : X = 0 := by
  let b : Basis (Fin 3) ℝ E3 :=
    basisOfLinearIndependentOfCardEqFinrank g.frame_independent (by simp [E3])
  have hrepr : (∑ i, b.repr X i • (![g.data.v 0, g.data.v 1, g.data.axis] : Fin 3 → E3) i) = X := by
    simpa only [b, coe_basisOfLinearIndependentOfCardEqFinrank] using b.sum_repr X
  have h := congrArg (fun Y : E3 => ⟪X, Y⟫) hrepr
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, inner_add_right, real_inner_smul_right, h0, h1, haxis,
    mul_zero, zero_add, real_inner_self_eq_norm_sq] at h
  exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero h.symm)

lemma normal_gram_strict {V : Config} {m : PlaneModel V} (g : RepairGeometry V m) :
    0 < 1 - ⟪g.data.v 0, g.data.v 1⟫ ^ 2 := by
  let z := ⟪g.data.v 0, g.data.v 1⟫
  have hcs := abs_real_inner_le_norm (g.data.v 0) (g.data.v 1)
  rw [g.data.v_norm 0, g.data.v_norm 1, mul_one] at hcs
  have hzbound : z ^ 2 ≤ 1 := by
    have habs : |z| ≤ 1 := hcs
    nlinarith [sq_abs z, abs_nonneg z]
  by_contra! hn
  have hzsq : z ^ 2 = 1 := by linarith
  have hvec : g.data.v 1 - z • g.data.v 0 = 0 := by
    have heq := norm_sub_sq_real (g.data.v 1) (z • g.data.v 0)
    simp only [real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      g.data.v_norm, mul_one, sq_abs, real_inner_comm (g.data.v 0) (g.data.v 1)] at heq
    have hnorm : ‖g.data.v 1 - z • g.data.v 0‖ = 0 := by
      nlinarith [norm_nonneg (g.data.v 1 - z • g.data.v 0)]
    exact norm_eq_zero.mp hnorm
  have hrel : g.data.v 1 = z • g.data.v 0 := sub_eq_zero.mp hvec
  have he := congrArg (fun X : E3 => ⟪V (0 : Fin 3).castSucc - V (2 : Fin 3).castSucc, X⟫) hrel
  simp only [real_inner_smul_right, g.base_edge_inner] at he
  norm_num at he
  have hβ := ne_of_gt (g.data.beta_pos 0)
  field_simp [hβ] at he
  have hz0 : z = 0 := he.resolve_right hβ
  nlinarith

lemma radialFactor_pos {V : Config} {m : PlaneModel V} (g : RepairGeometry V m) :
    0 < g.data.radialFactor := by
  rw [g.data.radialFactor_gram]
  have h0 := g.data.beta_pos 0
  have h1 := g.data.beta_pos 1
  exact mul_pos (div_pos (by positivity) (g.data.beta_pos 2))
    g.normal_gram_strict

theorem baseUnit_difference {V : Config} {m : PlaneModel V} (g : RepairGeometry V m)
    (i j : Fin 3) :
    g.data.baseUnit i - g.data.baseUnit j =
      g.data.radialFactor • (V j.castSucc - V i.castSucc) := by
  apply sub_eq_zero.mp
  apply g.eq_zero_of_frame_inner
  · rw [inner_sub_left, real_inner_smul_left, g.data.baseUnit_difference_inner,
      g.base_edge_inner]
    ring
  · rw [inner_sub_left, real_inner_smul_left, g.data.baseUnit_difference_inner,
      g.base_edge_inner]
    ring
  · simp [inner_sub_left, real_inner_smul_left, g.data.baseUnit_orthogonal,
      g.base_edge_orthogonal]

def radialCenter {V : Config} {m : PlaneModel V} (g : RepairGeometry V m) : E3 :=
  V (0 : Fin 3).castSucc + g.data.radialFactor⁻¹ • g.data.baseUnit 0

def radialRadius {V : Config} {m : PlaneModel V} (g : RepairGeometry V m) : ℝ :=
  g.data.radialFactor⁻¹

lemma radialRadius_pos {V : Config} {m : PlaneModel V} (g : RepairGeometry V m) :
    0 < g.radialRadius := inv_pos.mpr g.radialFactor_pos

theorem radial_identity {V : Config} {m : PlaneModel V} (g : RepairGeometry V m)
    (i : Fin 3) : g.radialCenter - V i.castSucc = g.radialRadius • g.data.baseUnit i := by
  have h := congrArg (fun X : E3 => g.data.radialFactor⁻¹ • X) (g.baseUnit_difference 0 i)
  simp only [smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt g.radialFactor_pos), one_smul] at h
  dsimp [radialCenter, radialRadius]
  rw [sub_eq_iff_eq_add] at h
  have h0 : (0 : Fin 3).castSucc = (0 : Fin 4) := rfl
  rw [h0] at h
  rw [h]
  abel

theorem radial_independent_pair {V : Config} {m : PlaneModel V} (g : RepairGeometry V m) :
    ∃ i j : Fin 3, LinearIndependent ℝ ![g.data.baseUnit i, g.data.baseUnit j] := by
  by_contra! hn
  have hu0 : g.data.baseUnit 0 ≠ 0 := by
    intro hz
    have h := g.data.baseUnit_norm 0
    rw [hz, norm_zero] at h
    norm_num at h
  have hmul (i : Fin 3) : ∃ a : ℝ, a • g.data.baseUnit 0 = g.data.baseUnit i := by
    by_contra h
    push Not at h
    have hi : LinearIndependent ℝ ![g.data.baseUnit i, g.data.baseUnit 0] := by
      rw [linearIndependent_fin2]
      exact ⟨hu0, h⟩
    exact hn i 0 hi
  obtain ⟨a, ha⟩ := hmul 1
  obtain ⟨b, hb⟩ := hmul 2
  let c₀ := g.radialRadius * (b - 1)
  let c₁ := g.radialRadius * (b - a)
  have he0 : V (0 : Fin 3).castSucc - V (2 : Fin 3).castSucc =
      c₀ • g.data.baseUnit 0 := by
    calc
      V (0 : Fin 3).castSucc - V (2 : Fin 3).castSucc =
          (g.radialCenter - V (2 : Fin 3).castSucc) -
            (g.radialCenter - V (0 : Fin 3).castSucc) := by abel
      _ = _ := by rw [g.radial_identity 2, g.radial_identity 0, ← hb]; dsimp [c₀]; module
  have he1 : V (1 : Fin 3).castSucc - V (2 : Fin 3).castSucc =
      c₁ • g.data.baseUnit 0 := by
    calc
      V (1 : Fin 3).castSucc - V (2 : Fin 3).castSucc =
          (g.radialCenter - V (2 : Fin 3).castSucc) -
            (g.radialCenter - V (1 : Fin 3).castSucc) := by abel
      _ = _ := by rw [g.radial_identity 2, g.radial_identity 1, ← hb, ← ha]; dsimp [c₁]; module
  have h00 := g.base_edge_inner 2 0 0
  have h01 := g.base_edge_inner 2 0 1
  have h11 := g.base_edge_inner 2 1 1
  rw [he0, real_inner_smul_left] at h00 h01
  rw [he1, real_inner_smul_left] at h11
  norm_num at h00 h01 h11
  have hc0 : c₀ ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at h00
    have hβ0 := ne_of_gt (g.data.beta_pos 0)
    field_simp [hβ0] at h00
    norm_num at h00
  have hperp : ⟪g.data.baseUnit 0, g.data.v 1⟫ = 0 :=
    h01.resolve_left hc0
  rw [hperp, mul_zero] at h11
  have hβ1 := ne_of_gt (g.data.beta_pos 1)
  field_simp [hβ1] at h11
  norm_num at h11

lemma radialCenter_inner_axis {V : Config} {m : PlaneModel V} (g : RepairGeometry V m) :
    ⟪g.radialCenter, g.data.axis⟫ = m.level (Fin.last 3) := by
  simp only [radialCenter, inner_add_left, real_inner_smul_left,
    g.data.baseUnit_orthogonal, mul_zero, add_zero]
  rw [g.axis_base_normal, real_inner_comm (m.normal (Fin.last 3)) (V (0 : Fin 3).castSucc)]
  exact m.facet_eq (Fin.last 3) (0 : Fin 3).castSucc (by simp)

lemma radial_apex_height_ne {V : Config} {m : PlaneModel V} (g : RepairGeometry V m) :
    ⟪g.radialCenter - V (Fin.last 3), g.data.axis⟫ ≠ 0 := by
  rw [inner_sub_left, g.radialCenter_inner_axis, g.axis_base_normal,
    real_inner_comm (m.normal (Fin.last 3)) (V (Fin.last 3))]
  exact ne_of_gt (sub_pos.mpr (m.opposite_strict (Fin.last 3)))

def radialGeometry {V : Config} {m : PlaneModel V} (g : RepairGeometry V m) :
    RadialGeometry V g.data where
  center := g.radialCenter
  radius := g.radialRadius
  radius_pos := g.radialRadius_pos
  radial := g.radial_identity
  independent_pair := g.radial_independent_pair
  apex_height_ne := g.radial_apex_height_ne

lemma radialCenter_mem_plane {V : Config} {m : PlaneModel V} (g : RepairGeometry V m) :
    g.radialCenter ∈ (supportingPlane V (Fin.last 3) : Set E3) := by
  rw [m.plane_eq]
  change ⟪m.normal (Fin.last 3), g.radialCenter⟫ = m.level (Fin.last 3)
  rw [← g.axis_base_normal, ← real_inner_comm g.data.axis g.radialCenter]
  exact g.radialCenter_inner_axis

lemma radialCenter_dist {V : Config} {m : PlaneModel V} (g : RepairGeometry V m)
    (i : Fin 3) : dist g.radialCenter (V i.castSucc) = g.radialRadius := by
  rw [dist_eq_norm, g.radial_identity, norm_smul, g.data.baseUnit_norm, mul_one,
    Real.norm_eq_abs, abs_of_pos g.radialRadius_pos]

theorem circle_identification {V : Config} (hV : Nondegenerate V) {m : PlaneModel V}
    (g : RepairGeometry V m) {Q : E3} {R : ℝ}
    (hQ : Q ∈ (supportingPlane V (Fin.last 3) : Set E3))
    (hcircle : ∀ i : Fin 3, dist Q (V i.castSucc) = R) :
    g.radialCenter = Q ∧ g.radialRadius = R := by
  let T : Affine.Simplex ℝ E3 2 := {
    points := fun i => V i.castSucc
    independent := AffineIndependent.comp_embedding Fin.castSuccEmb hV }
  have hspan : supportingPlane V (Fin.last 3) =
      affineSpan ℝ (Set.range T.points) := by
    simp only [supportingPlane, faceVertices_last_eq_range, T]
  have hQ' : Q = T.circumcenter := T.eq_circumcenter_of_dist_eq
    (by simpa only [hspan, AffineSubspace.mem_coe] using hQ)
    (fun i => by simpa [T, dist_comm] using hcircle i)
  have hC' : g.radialCenter = T.circumcenter := T.eq_circumcenter_of_dist_eq
    (by simpa only [hspan, AffineSubspace.mem_coe] using g.radialCenter_mem_plane)
    (fun i => by simpa [T, dist_comm] using g.radialCenter_dist i)
  have hCQ : g.radialCenter = Q := hC'.trans hQ'.symm
  refine ⟨hCQ, ?_⟩
  have h := g.radialCenter_dist 0
  rw [hCQ, hcircle 0] at h
  exact h.symm

end RepairGeometry
end ShieldsKazarinoff
