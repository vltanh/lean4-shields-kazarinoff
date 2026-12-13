module

public import ShieldsKazarinoff.PlanesDual
public import ShieldsKazarinoff.Deficit

/-!
# Explicit dual vectors

The base vectors come from swapping projected outward normals. The
affine triangle identity controls their contribution to the certificate.
-/

@[expose] public section

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff

namespace DeficitData

def baseUnit (d : DeficitData) (i : Fin 3) : E3 :=
  -(d.beta i)⁻¹ •
    (d.beta (i + 2) • d.v (i + 1) + d.beta (i + 1) • d.v (i + 2))

lemma cyclic_balance (d : DeficitData) (i : Fin 3) :
    d.beta i • d.v i + d.beta (i + 1) • d.v (i + 1) +
      d.beta (i + 2) • d.v (i + 2) = 0 := by
  have h := d.balance
  rw [Fin.sum_univ_three] at h
  fin_cases i <;> norm_num <;> convert h using 1 <;> abel

lemma baseUnit_norm (d : DeficitData) (i : Fin 3) : ‖d.baseUnit i‖ = 1 := by
  have hb := d.cyclic_balance i
  have heq : d.beta (i + 1) • d.v (i + 1) +
      d.beta (i + 2) • d.v (i + 2) = -(d.beta i • d.v i) := by
    apply eq_neg_of_add_eq_zero_right
    simpa [add_assoc] using hb
  have hnorm : ‖d.beta (i + 1) • d.v (i + 1) +
      d.beta (i + 2) • d.v (i + 2)‖ = d.beta i := by
    rw [heq, norm_neg, norm_smul, d.v_norm i, mul_one,
      Real.norm_eq_abs, abs_of_pos (d.beta_pos i)]
  have hswap : ‖d.beta (i + 2) • d.v (i + 1) +
      d.beta (i + 1) • d.v (i + 2)‖ ^ 2 = (d.beta i) ^ 2 := by
    have h₁ := norm_add_sq_real (d.beta (i + 1) • d.v (i + 1))
      (d.beta (i + 2) • d.v (i + 2))
    have h₂ := norm_add_sq_real (d.beta (i + 2) • d.v (i + 1))
      (d.beta (i + 1) • d.v (i + 2))
    simp only [norm_smul, Real.norm_eq_abs, d.v_norm, mul_one,
      sq_abs, real_inner_smul_left, real_inner_smul_right] at h₁ h₂
    rw [hnorm] at h₁
    nlinarith
  have hswap' : ‖d.beta (i + 2) • d.v (i + 1) +
      d.beta (i + 1) • d.v (i + 2)‖ = d.beta i := by
    nlinarith [d.beta_pos i, norm_nonneg
      (d.beta (i + 2) • d.v (i + 1) + d.beta (i + 1) • d.v (i + 2))]
  rw [baseUnit, norm_smul, hswap', Real.norm_eq_abs, abs_neg,
    abs_inv, abs_of_pos (d.beta_pos i), inv_mul_cancel₀ (ne_of_gt (d.beta_pos i))]

lemma baseUnit_orthogonal (d : DeficitData) (i : Fin 3) :
    ⟪d.baseUnit i, d.axis⟫ = 0 := by
  simp [baseUnit, inner_add_left, real_inner_smul_left, d.orthogonal]

/-- Signed affine triangle identity.  Side incidence is the only information
about the triangle needed; the circumcenter may lie outside the triangle. -/
theorem base_affine_identity (d : DeficitData) (A : Fin 3 → E3)
    (b : Fin 3 → ℝ)
    (hside : ∀ i j, j ≠ i → ⟪A j, d.v i⟫ = b i) (X : E3) :
    (∑ j, ⟪X - A j, d.baseUnit j⟫) =
      ∑ i, d.coefficient i * (b i - ⟪X, d.v i⟫) := by
  have h01 := hside 0 1 (by decide)
  have h02 := hside 0 2 (by decide)
  have h10 := hside 1 0 (by decide)
  have h12 := hside 1 2 (by decide)
  have h20 := hside 2 0 (by decide)
  have h21 := hside 2 1 (by decide)
  simp only [Fin.sum_univ_three, baseUnit, coefficient, triCoefficient]
  norm_num
  simp only [inner_neg_right, real_inner_smul_right, inner_add_right, inner_sub_left,
    h01, h02, h10, h12, h20, h21, div_eq_mul_inv]
  ring

end DeficitData

/-- The four explicit vectors, with apex indexed by `Fin.last 3`. -/
def repairDual (d : DeficitData) : Config :=
  Fin.lastCases (-d.repair) d.baseUnit

lemma repairDual_norm_le_one (d : DeficitData) (i : Fin 4) :
    ‖repairDual d i‖ ≤ 1 := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change ‖-d.repair‖ ≤ 1
    simpa only [norm_neg] using deficit_norm_le_one d
  · simpa [repairDual] using (d.baseUnit_norm j).le

/-- Geometric compatibility of the normals with a chosen base.  This structure
contains incidences and linear identities only, and no certificate margin. -/
structure RepairGeometry (V : Config) (m : PlaneModel V) where
  data : DeficitData
  sideLevel : Fin 3 → ℝ
  side_incidence : ∀ i j : Fin 3, j ≠ i →
    ⟪V j.castSucc, data.v i⟫ = sideLevel i
  normal_eq : ∀ i : Fin 3, data.normal i = m.normal i.castSucc
  axis_base_normal : data.axis = m.normal (Fin.last 3)
  beta_altitude : ∀ i : Fin 3,
    data.beta i * m.slack i.castSucc (V i.castSucc) = data.scale i
  base_slack : ∀ i j : Fin 3,
    m.slack i.castSucc (V j.castSucc) =
      data.scale i * (sideLevel i - ⟪V j.castSucc, data.v i⟫)

namespace RepairGeometry

lemma repair_inner {V : Config} {m : PlaneModel V} (g : RepairGeometry V m) (X : E3) :
    ⟪X - V (Fin.last 3), -g.data.repair⟫ =
      ∑ i : Fin 3, g.data.deficit i * m.slack i.castSucc X := by
  simp only [DeficitData.repair, inner_neg_right, inner_sum, real_inner_smul_right]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [g.normal_eq i, inner_sub_left]
  have hlast : Fin.last 3 ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
  have hi := m.facet_eq i.castSucc (Fin.last 3) hlast
  rw [real_inner_comm (m.normal i.castSucc) X,
    real_inner_comm (m.normal i.castSucc) (V (Fin.last 3)), hi]
  dsimp [PlaneModel.slack]
  ring

lemma dual_value_base {V : Config} {m : PlaneModel V} (g : RepairGeometry V m)
    (j : Fin 3) :
    dualValue V (repairDual g.data) (V j.castSucc) =
      ∑ i : Fin 3, (g.data.coefficient i / g.data.scale i + g.data.deficit i) *
        m.slack i.castSucc (V j.castSucc) := by
  rw [dualValue, Fin.sum_univ_castSucc]
  simp only [repairDual, Fin.lastCases_castSucc, Fin.lastCases_last]
  rw [g.data.base_affine_identity (fun i => V i.castSucc) g.sideLevel g.side_incidence,
    g.repair_inner, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [g.base_slack i j]
  field_simp [ne_of_gt (g.data.scale_pos i)]

lemma base_vertex_margin {V : Config} {m : PlaneModel V} (g : RepairGeometry V m)
    (j : Fin 3) :
    kappa * m.functional (V j.castSucc) ≤
      dualValue V (repairDual g.data) (V j.castSucc) := by
  rw [g.dual_value_base, PlaneModel.functional, Fin.sum_univ_castSucc]
  have hj : j.castSucc ≠ Fin.last 3 := Fin.castSucc_ne_last j
  rw [m.vertex_slack_eq_zero hj, add_zero, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hδ : kappa ≤ g.data.coefficient i / g.data.scale i + g.data.deficit i := by
    have h := le_max_right 0 (kappa - g.data.coefficient i / g.data.scale i)
    change kappa ≤ g.data.coefficient i / g.data.scale i +
      max 0 (kappa - g.data.coefficient i / g.data.scale i)
    linarith
  exact mul_le_mul_of_nonneg_right hδ (m.vertex_slack_nonneg _ _)

lemma apex_dual_value {V : Config} {m : PlaneModel V} (g : RepairGeometry V m) :
    dualValue V (repairDual g.data) (V (Fin.last 3)) =
      ∑ i : Fin 3, ⟪V (Fin.last 3) - V i.castSucc, g.data.baseUnit i⟫ := by
  simp [dualValue, Fin.sum_univ_castSucc, repairDual]

theorem all_vertex_margins {V : Config} {m : PlaneModel V} (g : RepairGeometry V m)
    (hapex : kappa * m.slack (Fin.last 3) (V (Fin.last 3)) ≤
      ∑ i : Fin 3, ⟪V (Fin.last 3) - V i.castSucc, g.data.baseUnit i⟫) :
    ∀ j, kappa * m.functional (V j) ≤ dualValue V (repairDual g.data) (V j) := by
  intro j
  refine Fin.lastCases ?_ (fun i => g.base_vertex_margin i) j
  rw [g.apex_dual_value, PlaneModel.functional, Fin.sum_univ_castSucc]
  have hz : ∀ i : Fin 3, m.slack i.castSucc (V (Fin.last 3)) = 0 := by
    intro i
    exact m.vertex_slack_eq_zero (Fin.castSucc_ne_last i).symm
  simpa only [hz, Finset.sum_const_zero, zero_add] using hapex

theorem plane_bound {V : Config} {m : PlaneModel V} (g : RepairGeometry V m)
    (hapex : kappa * m.slack (Fin.last 3) (V (Fin.last 3)) ≤
      ∑ i : Fin 3, ⟪V (Fin.last 3) - V i.castSucc, g.data.baseUnit i⟫)
    {P : E3} (hP : P ∈ carrier V) :
    kappa * planeFaceSum V P ≤ vertexSum V P :=
  plane_bound_of_vertex_dual m (repairDual g.data) (repairDual_norm_le_one g.data)
    (g.all_vertex_margins hapex) hP

end RepairGeometry

/-- A nonzero vertical component makes Cauchy strict against every unit-ball
vector whose unit-norm case is horizontal. -/
lemma cauchy_strict_of_vertical {x u axis : E3}
    (hu : ‖u‖ ≤ 1) (hvertical : ⟪x, axis⟫ ≠ 0)
    (hhorizontal : ‖u‖ = 1 → ⟪u, axis⟫ = 0) :
    ⟪x, u⟫ < ‖x‖ := by
  have hx : x ≠ 0 := by rintro rfl; simp at hvertical
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hCS := real_inner_le_norm x u
  have hmul := mul_le_mul_of_nonneg_left hu hxnorm.le
  have hle : ⟪x, u⟫ ≤ ‖x‖ := by nlinarith
  by_contra! hn
  have heq : ⟪x, u⟫ = ‖x‖ := le_antisymm hle hn
  have hun : ‖u‖ = 1 := by nlinarith
  have hparallel : x = ‖x‖ • u := by
    have hmul : ⟪x, u⟫ = ‖x‖ * ‖u‖ := by rw [hun, mul_one]; exact heq
    simpa [hun] using (inner_eq_norm_mul_iff_real.mp hmul)
  apply hvertical
  rw [hparallel, real_inner_smul_left, hhorizontal hun, mul_zero]

lemma repair_horizontal_of_norm_eq_one (d : DeficitData) (h : ‖d.repair‖ = 1) :
    ⟪d.repair, d.axis⟫ = 0 := by
  have heq := deficit_norm_eq_one_horizontal d h
  rw [DeficitData.repair, sum_inner]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : 0 < d.deficit i
  · simp [real_inner_smul_left, DeficitData.normal, inner_add_left,
      d.orthogonal i, heq i hi]
  · have hz : d.deficit i = 0 := le_antisymm (not_lt.mp hi) (d.deficit_nonneg i)
    simp [hz]

theorem repair_cauchy_strict (d : DeficitData) {Q D : E3}
    (hheight : ⟪Q - D, d.axis⟫ ≠ 0) :
    ⟪Q - D, -d.repair⟫ < dist Q D := by
  rw [dist_eq_norm]
  apply cauchy_strict_of_vertical (by simpa using deficit_norm_le_one d) hheight
  intro h
  rw [inner_neg_left, repair_horizontal_of_norm_eq_one d (by simpa using h), neg_zero]

/-- The circle data needed for strictness.  `independent_pair` is a geometric
noncollinearity condition, not an inequality or an equality-case conclusion. -/
structure RadialGeometry (V : Config) (d : DeficitData) where
  center : E3
  radius : ℝ
  radius_pos : 0 < radius
  radial : ∀ i : Fin 3, center - V i.castSucc = radius • d.baseUnit i
  independent_pair : ∃ i j : Fin 3,
    LinearIndependent ℝ ![d.baseUnit i, d.baseUnit j]
  apex_height_ne : ⟪center - V (Fin.last 3), d.axis⟫ ≠ 0

namespace RadialGeometry

lemma center_on_base_plane {V : Config} {m : PlaneModel V}
    (g : RepairGeometry V m) (r : RadialGeometry V g.data) :
    ⟪g.data.axis, r.center⟫ = m.level (Fin.last 3) := by
  have hrad := congrArg (fun X : E3 => ⟪X, g.data.axis⟫) (r.radial 0)
  simp only [inner_sub_left, real_inner_smul_left, g.data.baseUnit_orthogonal,
    mul_zero] at hrad
  have hside := m.facet_eq (Fin.last 3) ((0 : Fin 3).castSucc) (by simp)
  rw [← g.axis_base_normal] at hside
  rw [real_inner_comm g.data.axis r.center,
    real_inner_comm g.data.axis (V (0 : Fin 3).castSucc)] at hrad
  linarith

lemma apex_height_formula {V : Config} {m : PlaneModel V}
    (g : RepairGeometry V m) (r : RadialGeometry V g.data) :
    m.slack (Fin.last 3) (V (Fin.last 3)) =
      -⟪V (Fin.last 3) - r.center, g.data.axis⟫ := by
  rw [PlaneModel.slack, ← g.axis_base_normal, inner_sub_left,
    real_inner_comm g.data.axis (V (Fin.last 3)),
    real_inner_comm g.data.axis r.center, center_on_base_plane g r]
  ring

lemma apex_radial_sum {V : Config} {d : DeficitData} (r : RadialGeometry V d) :
    (∑ i : Fin 3, ⟪V (Fin.last 3) - V i.castSucc, d.baseUnit i⟫) =
      3 * r.radius + ⟪V (Fin.last 3) - r.center, ∑ i, d.baseUnit i⟫ := by
  have heq : ∀ i : Fin 3,
      ⟪V (Fin.last 3) - V i.castSucc, d.baseUnit i⟫ =
        r.radius + ⟪V (Fin.last 3) - r.center, d.baseUnit i⟫ := by
    intro i
    have hv : V (Fin.last 3) - V i.castSucc =
        (V (Fin.last 3) - r.center) + (r.center - V i.castSucc) := by abel
    rw [hv, inner_add_left, r.radial i, real_inner_smul_left,
      real_inner_self_eq_norm_sq, d.baseUnit_norm i]
    ring
  simp only [heq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, inner_sum]

/-- Simultaneous equality in the base Cauchy inequalities forces the point to be
the planar circumcenter, including the case of an obtuse base. -/
theorem center_of_base_equalities {V : Config} {d : DeficitData}
    (r : RadialGeometry V d) {P : E3}
    (hEq : ∀ i : Fin 3, ⟪P - V i.castSucc, d.baseUnit i⟫ = dist P (V i.castSucc)) :
    P = r.center := by
  have halign : ∀ i : Fin 3,
      P - V i.castSucc = ‖P - V i.castSucc‖ • d.baseUnit i := by
    intro i
    have heq : ⟪P - V i.castSucc, d.baseUnit i⟫ =
        ‖P - V i.castSucc‖ * ‖d.baseUnit i‖ := by
      rw [d.baseUnit_norm i, mul_one]
      simpa [dist_eq_norm] using hEq i
    simpa [d.baseUnit_norm i] using inner_eq_norm_mul_iff_real.mp heq
  have hdiff : ∀ i : Fin 3,
      P - r.center = (‖P - V i.castSucc‖ - r.radius) • d.baseUnit i := by
    intro i
    calc
      P - r.center = (P - V i.castSucc) - (r.center - V i.castSucc) := by abel
      _ = ‖P - V i.castSucc‖ • d.baseUnit i - r.radius • d.baseUnit i :=
        congrArg₂ (· - ·) (halign i) (r.radial i)
      _ = _ := (sub_smul _ _ _).symm
  obtain ⟨i, j, hij⟩ := r.independent_pair
  let a := ‖P - V i.castSucc‖ - r.radius
  let b := ‖P - V j.castSucc‖ - r.radius
  have hrelation : (∑ k : Fin 2, (![a, -b] : Fin 2 → ℝ) k •
      (![d.baseUnit i, d.baseUnit j] : Fin 2 → E3) k) = 0 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      neg_smul]
    have hi : a • d.baseUnit i = P - r.center := (hdiff i).symm
    have hj : b • d.baseUnit j = P - r.center := (hdiff j).symm
    rw [hi, hj]
    abel
  have hzero := (Fintype.linearIndependent_iff.mp hij) (![a, -b]) hrelation 0
  have ha : a = 0 := by simpa using hzero
  apply sub_eq_zero.mp
  rw [hdiff i]
  change a • d.baseUnit i = 0
  rw [ha, zero_smul]

theorem some_cauchy_strict {V : Config} {d : DeficitData}
    (r : RadialGeometry V d) (P : E3) :
    ∃ i : Fin 4, ⟪P - V i, repairDual d i⟫ < dist P (V i) := by
  by_cases hb : ∃ i : Fin 3, ⟪P - V i.castSucc, d.baseUnit i⟫ < dist P (V i.castSucc)
  · obtain ⟨i, hi⟩ := hb
    exact ⟨i.castSucc, by simpa [repairDual] using hi⟩
  · have hEq : ∀ i : Fin 3,
        ⟪P - V i.castSucc, d.baseUnit i⟫ = dist P (V i.castSucc) := by
      intro i
      apply le_antisymm
      · simpa [d.baseUnit_norm i, dist_eq_norm] using
          real_inner_le_norm (P - V i.castSucc) (d.baseUnit i)
      · exact le_of_not_gt (fun h => hb ⟨i, h⟩)
    have hP := r.center_of_base_equalities hEq
    subst P
    refine ⟨Fin.last 3, ?_⟩
    change ⟪r.center - V (Fin.last 3), -d.repair⟫ < dist r.center (V (Fin.last 3))
    exact repair_cauchy_strict d r.apex_height_ne

end RadialGeometry

theorem strict_plane_bound_of_repair {V : Config} {m : PlaneModel V}
    (g : RepairGeometry V m) (r : RadialGeometry V g.data)
    (hapex : kappa * m.slack (Fin.last 3) (V (Fin.last 3)) ≤
      ∑ i : Fin 3, ⟪V (Fin.last 3) - V i.castSucc, g.data.baseUnit i⟫)
    {P : E3} (hP : P ∈ carrier V) :
    kappa * planeFaceSum V P < vertexSum V P :=
  strict_plane_bound_of_vertex_dual m (repairDual g.data) (repairDual_norm_le_one g.data)
    (g.all_vertex_margins hapex) hP (r.some_cauchy_strict P)

end ShieldsKazarinoff
